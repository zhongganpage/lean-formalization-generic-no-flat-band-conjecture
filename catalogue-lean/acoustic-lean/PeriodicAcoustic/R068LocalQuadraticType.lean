import PeriodicAcoustic.R068QuadraticCalibration
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! A smooth calibrated quadratic does not change between its scalar and
two chiral types locally; the chiral coefficient has a differentiable square
root near every point at which it is nonzero. -/

noncomputable section

open Filter
open scoped Topology

namespace PeriodicAcoustic.Remark068

theorem quadratic_calibration_coefficients (A B D : ℂ) (R : ℝ) (hR : 0 < R)
    (h : ∀ x y : ℝ, ‖quadraticSymbol A B D x y‖^2 = R^2*(x^2+y^2)^2) :
    (‖A‖ = R ∧ B = 0 ∧ D = 0) ∨
      (A = 0 ∧ ‖B‖ = R ∧ D = Complex.I * B) ∨
      (A = 0 ∧ ‖B‖ = R ∧ D = -Complex.I * B) := by
  obtain ⟨C,hC,hCType⟩ := complex_quadratic_calibration_normal_form A B D R hR h
  rcases hCType with hSc | hPos | hNeg
  · have h₁ : A+B = C := by simpa [quadraticSymbol] using hSc 1 0
    have h₂ : A-B = C := by simpa [quadraticSymbol,sub_eq_add_neg] using hSc 0 1
    have h₃ : 2*A+2*D = 2*C := by simpa [quadraticSymbol,mul_comm,one_add_one_eq_two] using hSc 1 1
    have hA : A = C := by linear_combination h₁/2+h₂/2
    exact Or.inl ⟨by rw [hA]; exact hC,by linear_combination h₁/2-h₂/2,by linear_combination h₃/2-hA⟩
  · have h₁ : A+B = C := by simpa [quadraticSymbol] using hPos 1 0
    have h₂ : A-B = -C := by
      simpa [quadraticSymbol,sub_eq_add_neg,Complex.I_sq] using hPos 0 1
    have h₃ : 2*A+2*D = C*(1+Complex.I)^2 := by simpa [quadraticSymbol,one_add_one_eq_two] using hPos 1 1
    have hA : A = 0 := by linear_combination h₁/2+h₂/2
    have hB : B = C := by linear_combination h₁/2-h₂/2
    refine Or.inr (Or.inl ⟨hA,by rw [hB]; exact hC,?_⟩)
    have hI := Complex.I_sq
    linear_combination h₃/2-hA-Complex.I*hB+(C/2)*hI
  · have h₁ : A+B = C := by simpa [quadraticSymbol] using hNeg 1 0
    have h₂ : A-B = -C := by
      simpa [quadraticSymbol,sub_eq_add_neg,Complex.I_sq] using hNeg 0 1
    have h₃ : 2*A+2*D = C*(1-Complex.I)^2 := by simpa [quadraticSymbol,one_add_one_eq_two] using hNeg 1 1
    have hA : A = 0 := by linear_combination h₁/2+h₂/2
    have hB : B = C := by linear_combination h₁/2-h₂/2
    refine Or.inr (Or.inr ⟨hA,by rw [hB]; exact hC,?_⟩)
    have hI := Complex.I_sq
    linear_combination h₃/2-hA+Complex.I*hB+(C/2)*hI

theorem quadratic_calibration_type_locally_constant
    {X : Type*} [TopologicalSpace X] (A B D : X → ℂ) (x₀ : X)
    (hA : ContinuousAt A x₀) (hB : ContinuousAt B x₀) (hD : ContinuousAt D x₀)
    (R : ℝ) (hR : 0 < R)
    (h : ∀ᶠ x in 𝓝 x₀, ∀ u v : ℝ, ‖quadraticSymbol (A x) (B x) (D x) u v‖^2 =
      R^2*(u^2+v^2)^2) :
    (∀ᶠ x in 𝓝 x₀, ‖A x‖ = R ∧ B x = 0 ∧ D x = 0) ∨
      (∀ᶠ x in 𝓝 x₀, A x = 0 ∧ ‖B x‖ = R ∧ D x = Complex.I * B x) ∨
      (∀ᶠ x in 𝓝 x₀, A x = 0 ∧ ‖B x‖ = R ∧ D x = -Complex.I * B x) := by
  have hCases := h.mono fun x hx => quadratic_calibration_coefficients (A x) (B x) (D x) R hR hx
  rcases hCases.self_of_nhds with hSc | hPlus | hMinus
  · have hANe : A x₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hSc.1]; exact hR.ne')
    refine Or.inl ?_
    filter_upwards [hCases, hA.eventually_ne hANe] with x hCase hNe
    rcases hCase with hS | hP | hM
    · exact hS
    · exact False.elim (hNe hP.1)
    · exact False.elim (hNe hM.1)
  · have hBNe : B x₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hPlus.2.1]; exact hR.ne')
    let f (x : X) := (D x/B x).im
    have hF : ContinuousAt f x₀ := Complex.continuous_im.continuousAt.comp (hD.div hB hBNe)
    have hPlusValue : f x₀ = 1 := by
      simp [f,hPlus.2.2,hBNe]
    have hNear : ∀ᶠ x in 𝓝 x₀, 0 < f x :=
      hF (Ioi_mem_nhds (by rw [hPlusValue]; exact zero_lt_one))
    refine Or.inr (Or.inl ?_)
    filter_upwards [hCases, hB.eventually_ne hBNe, hNear] with x hCase hNe hPos
    rcases hCase with hS | hP | hM
    · exact False.elim (hNe hS.2.1)
    · exact hP
    · simp only [f,hM.2.2,neg_mul,neg_div,mul_div_cancel_right₀ _ hNe,
        Complex.neg_im,Complex.I_im] at hPos
      norm_num at hPos
  · have hBNe : B x₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hMinus.2.1]; exact hR.ne')
    let f (x : X) := (D x/B x).im
    have hF : ContinuousAt f x₀ := Complex.continuous_im.continuousAt.comp (hD.div hB hBNe)
    have hMinusValue : f x₀ = -1 := by
      simp only [f,hMinus.2.2,neg_mul,neg_div,mul_div_cancel_right₀ _ hBNe,
        Complex.neg_im,Complex.I_im]
    have hNear : ∀ᶠ x in 𝓝 x₀, f x < 0 :=
      hF (Iio_mem_nhds (by rw [hMinusValue]; norm_num))
    refine Or.inr (Or.inr ?_)
    filter_upwards [hCases, hB.eventually_ne hBNe, hNear] with x hCase hNe hNeg
    rcases hCase with hS | hP | hM
    · exact False.elim (hNe hS.2.1)
    · simp [f,hP.2.2,hNe] at hNeg
      norm_num at hNeg
    · exact hM

/-- Rotation puts the argument of the square root at the branch value 1
at the reference point, irrespective of the phase of the coefficient. -/
theorem exists_differentiable_square_root_of_nonzero
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : X → ℂ) (x₀ : X) (hB : DifferentiableAt ℝ B x₀) (hNe : B x₀ ≠ 0) :
    ∃ L : X → ℂ, DifferentiableAt ℝ L x₀ ∧ ∀ x, L x^2 = B x := by
  let C : ℂ := B x₀ ^ ((2 : ℂ)⁻¹)
  let L (x : X) := C * ((B x / B x₀) ^ ((2 : ℂ)⁻¹))
  have hS : B x₀ / B x₀ ∈ Complex.slitPlane := by
    rw [div_self hNe]
    exact Complex.one_mem_slitPlane
  have hg : DifferentiableAt ℝ (fun z : ℂ => z ^ ((2 : ℂ)⁻¹)) (B x₀ / B x₀) :=
    (Complex.hasStrictDerivAt_cpow_const (c := (2 : ℂ)⁻¹) hS).hasDerivAt.differentiableAt.restrictScalars ℝ
  have hDiv : DifferentiableAt ℂ (fun z : ℂ => z/B x₀) (B x₀) :=
    differentiableAt_id.div_const _
  have hf : DifferentiableAt ℝ (fun x => B x/B x₀) x₀ :=
    (hDiv.restrictScalars ℝ).comp x₀ hB
  have hh : DifferentiableAt ℝ (fun x => (B x/B x₀)^((2 : ℂ)⁻¹)) x₀ := by
    have hcomp := hg.comp x₀ hf
    simpa only [Function.comp_def] using hcomp
  have hMul : DifferentiableAt ℂ (fun z : ℂ => C*z) ((B x₀/B x₀)^((2 : ℂ)⁻¹)) :=
    (differentiableAt_const C).mul differentiableAt_id
  have hPow (z : ℂ) : (z ^ ((2 : ℂ)⁻¹))^2 = z := by
    simp
  refine ⟨L, ?_, fun x => ?_⟩
  · have hcomp := (hMul.restrictScalars ℝ).comp x₀ hh
    simpa only [Function.comp_def,L] using hcomp
  · change (C * ((B x/B x₀)^((2 : ℂ)⁻¹)))^2 = B x
    rw [mul_pow,hPow,hPow]
    field_simp

end PeriodicAcoustic.Remark068
