import PeriodicAcoustic.VariableScalarConductivity
import PeriodicAcoustic.Class38DegreeTwoBudget

/-! The energy-independent correction in the two-sided gauge is small
with the matching parameter. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators ContDiff

namespace PeriodicAcoustic.Class66

attribute [local instance] circleHaarMeasureSpace

private theorem realDeriv_smooth {u : Cell → ℝ}
    (hu : SmoothPeriodicScalar (fun x => (u x : ℂ))) (i : Fin 3) :
    SmoothPeriodicScalar (fun x => (realCoordinateDeriv i u x : ℂ)) :=
  coordinateDeriv_ofReal u hu i ▸ hu.coordinateDerivative i

private theorem realDeriv_path {u : Cell → ℝ}
    (hu : SmoothPeriodicScalar (fun x => (u x : ℂ))) (i : Fin 3) (x : Cell) :
    HasDerivAt (fun t : ℝ => u (x+coordinateShift i t)) (realCoordinateDeriv i u x) 0 := by
  have h := hu.hasDerivAt_translate x i 0
  rw [coordinateShift_zero,add_zero,coordinateDeriv_ofReal u hu i] at h
  simpa only [Function.comp_def,Complex.reCLM_apply,Complex.ofReal_re] using
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h

private theorem halfDensity_deriv_eq {α f : Cell → ℝ} (γ : ℝ)
    (hα : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ)))
    (hf_sq : ∀ x, f x ^ 2 = 1+γ*α x) (j : Fin 3) (x : Cell) :
    2*f x*realCoordinateDeriv j f x = γ*realCoordinateDeriv j α x := by
  have h₁ := (realDeriv_path hf j x).pow 2
  have h₂ := (hasDerivAt_const (x := (0 : ℝ)) (c := (1 : ℝ))).add ((realDeriv_path hα j x).const_mul γ)
  change HasDerivAt (fun t : ℝ => f (x+coordinateShift j t)^2) _ 0 at h₁
  norm_num only [coordinateShift_zero,add_zero,zero_add,Nat.cast_ofNat,Nat.reduceSubDiff,pow_one] at h₁ h₂
  have he : (fun t : ℝ => f (x+coordinateShift j t)^2) =
      fun t : ℝ => 1+γ*α (x+coordinateShift j t) := funext (fun t => hf_sq _)
  rw [he] at h₁
  exact h₁.unique h₂

private theorem halfDensity_secondDeriv_eq {α f : Cell → ℝ} (γ : ℝ)
    (hα : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ)))
    (hf_sq : ∀ x, f x ^ 2 = 1+γ*α x) (i j : Fin 3) (x : Cell) :
    2*f x*realCoordinateDeriv i (realCoordinateDeriv j f) x +
      2*realCoordinateDeriv i f x*realCoordinateDeriv j f x =
        γ*realCoordinateDeriv i (realCoordinateDeriv j α) x := by
  have h₁ := ((realDeriv_path hf i x).mul (realDeriv_path (realDeriv_smooth hf j) i x)).const_mul 2
  have h₂ := (realDeriv_path (realDeriv_smooth hα j) i x).const_mul γ
  change HasDerivAt (fun t : ℝ => 2*(f (x+coordinateShift i t)*realCoordinateDeriv j f (x+coordinateShift i t))) _ 0 at h₁
  have he : (fun t : ℝ => 2*(f (x+coordinateShift i t)*realCoordinateDeriv j f (x+coordinateShift i t))) =
      fun t : ℝ => γ*realCoordinateDeriv j α (x+coordinateShift i t) := by
    funext t
    rw [← mul_assoc, halfDensity_deriv_eq γ hα hf hf_sq]
  rw [he] at h₁
  have h := h₁.unique h₂
  simp only [coordinateShift_zero,add_zero] at h
  linarith only [h]

theorem halfDensity_deriv_bounds {α f : Cell → ℝ} (γ D : ℝ)
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hD₀ : 0 ≤ D)
    (hα : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ)))
    (hf₁ : ∀ x, 1 ≤ f x) (hf_sq : ∀ x, f x ^ 2 = 1+γ*α x)
    (hD₁ : ∀ i x, |realCoordinateDeriv i α x| ≤ D)
    (hD₂ : ∀ i j x, |realCoordinateDeriv i (realCoordinateDeriv j α) x| ≤ D) :
    (∀ i x, |realCoordinateDeriv i f x| ≤ γ*D/2) ∧
      ∀ i j x, |realCoordinateDeriv i (realCoordinateDeriv j f) x| ≤ γ*(D/2+D^2/4) := by
  have hFirst (i x) : |realCoordinateDeriv i f x| ≤ γ*D/2 := by
    have h := congrArg abs (halfDensity_deriv_eq γ hα hf hf_sq i x)
    rw [abs_mul, abs_mul (2:ℝ), abs_mul γ, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
      abs_of_nonneg (zero_le_one.trans (hf₁ x)), abs_of_nonneg hγ] at h
    have hBound := mul_le_mul_of_nonneg_left (hD₁ i x) hγ
    have hF := mul_le_mul_of_nonneg_right (hf₁ x) (abs_nonneg (realCoordinateDeriv i f x))
    nlinarith only [h,hBound,hF]
  refine ⟨hFirst, fun i j x => ?_⟩
  have h := halfDensity_secondDeriv_eq γ hα hf hf_sq i j x
  have hEq : 2*f x*realCoordinateDeriv i (realCoordinateDeriv j f) x =
      γ*realCoordinateDeriv i (realCoordinateDeriv j α) x -
        2*realCoordinateDeriv i f x*realCoordinateDeriv j f x := eq_sub_of_add_eq h
  have hr := (congrArg abs hEq).le.trans (abs_sub _ _)
  rw [abs_mul, abs_mul (2:ℝ), abs_mul γ, abs_mul (2*realCoordinateDeriv i f x),
    abs_mul (2:ℝ), abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    abs_of_nonneg (zero_le_one.trans (hf₁ x)), abs_of_nonneg hγ] at hr
  have hProd : |realCoordinateDeriv i f x| * |realCoordinateDeriv j f x| ≤ (γ*D/2)^2 := by
    rw [pow_two]
    exact mul_le_mul (hFirst i x) (hFirst j x) (abs_nonneg _) (by positivity)
  have hGamma : γ^2 ≤ γ := by nlinarith only [mul_nonneg hγ (sub_nonneg.mpr hγ₁)]
  have hF := mul_le_mul_of_nonneg_right (hf₁ x)
    (abs_nonneg (realCoordinateDeriv i (realCoordinateDeriv j f) x))
  nlinarith only [hr,hProd,hF,mul_le_mul_of_nonneg_left (hD₂ i j x) hγ,
    mul_le_mul_of_nonneg_right hGamma (sq_nonneg D)]

private theorem flux_derivative_eq (B : Field) (f : Cell → ℝ)
    (hB : ∀ i j, SmoothPeriodicScalar (fun x => (B x i j : ℂ)))
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ))) (i : Fin 3) (x : Cell) :
    scalarMomentum i (scalarPhysicalFlux B f i) x =
      -((∑ j, (realCoordinateDeriv i (fun y => B y i j) x*realCoordinateDeriv j f x +
        B x i j*realCoordinateDeriv i (realCoordinateDeriv j f) x) : ℝ) : ℂ) := by
  let v (y : Cell) := ∑ j, B y i j*realCoordinateDeriv j f y
  have hv : SmoothPeriodicScalar (fun y => (v y : ℂ)) := by
    change ContDiff ℝ ∞ (fun y => (v (torusProjection y) : ℂ))
    simp only [v, Complex.ofReal_sum, Complex.ofReal_mul]
    exact ContDiff.sum fun j _ => (hB i j).mul (realDeriv_smooth hf j)
  have hFlux : scalarPhysicalFlux B f i = fun x => -Complex.I * (v x : ℂ) := by
    funext y
    simp only [scalarPhysicalFlux, scalarMomentum, coordinateDeriv_ofReal f hf, v,
      Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hD := (hv.hasDerivAt_translate x i 0).const_mul (-Complex.I)
  rw [coordinateShift_zero,add_zero,coordinateDeriv_ofReal v hv i] at hD
  have hDeriv := hD.deriv
  change coordinateDeriv i (fun y => -Complex.I * (v y : ℂ)) x =
    -Complex.I * (realCoordinateDeriv i v x : ℂ) at hDeriv
  have hJ (j : Fin 3) :=
    (realDeriv_path (hB i j) i x).mul (realDeriv_path (realDeriv_smooth hf j) i x)
  have hPath := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) (fun j _ => hJ j)
  simp only [coordinateShift_zero,add_zero] at hPath
  have hDreal := (realDeriv_path hv i x).unique hPath
  rw [scalarMomentum, hFlux, hDeriv, hDreal, ← mul_assoc, neg_mul_neg, ← pow_two, Complex.I_sq, neg_one_mul]

/-- The exact energy-independent gauge symbol has a linear matching
bound under uniform coefficient, gradient and Hessian caps. -/
theorem norm_matchedGaugePotential_le (B : Field) (α f : Cell → ℝ) (γ D M M₁ : ℝ)
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hD₀ : 0 ≤ D) (hM : 0 ≤ M) (hM₁ : 0 ≤ M₁)
    (hB : ∀ i j, SmoothPeriodicScalar (fun x => (B x i j : ℂ)))
    (hα : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ)))
    (hf₁ : ∀ x, 1 ≤ f x) (hf_sq : ∀ x, f x ^ 2 = 1+γ*α x)
    (hD₁ : ∀ i x, |realCoordinateDeriv i α x| ≤ D)
    (hD₂ : ∀ i j x, |realCoordinateDeriv i (realCoordinateDeriv j α) x| ≤ D)
    (hBc : ∀ i j x, |B x i j| ≤ M)
    (hBd : ∀ i j x, |realCoordinateDeriv i (fun y => B y i j) x| ≤ M₁)
    (x : Cell) :
    ‖-(∑ i, scalarMomentum i (scalarPhysicalFlux B f i) x)/(f x : ℂ)‖ ≤
      γ * (9*(M₁*D/2+M*(D/2+D^2/4))) := by
  obtain ⟨h₁,h₂⟩ := halfDensity_deriv_bounds γ D hγ hγ₁ hD₀ hα hf hf₁ hf_sq hD₁ hD₂
  let C := M₁*(γ*D/2)+M*(γ*(D/2+D^2/4))
  have hTerm (i : Fin 3) : ‖scalarMomentum i (scalarPhysicalFlux B f i) x‖ ≤ 3*C := by
    rw [flux_derivative_eq B f hB hf, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← show (∑ _ : Fin 3, C) = 3*C by simp]
    apply Finset.sum_le_sum
    intro j _
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul (hBd i j x) (h₁ j x) (abs_nonneg _) hM₁)
      (mul_le_mul (hBc i j x) (h₂ i j x) (abs_nonneg _) hM)
  rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (zero_le_one.trans (hf₁ x))]
  calc
    _ ≤ ‖∑ i, scalarMomentum i (scalarPhysicalFlux B f i) x‖ :=
      div_le_self (norm_nonneg _) (hf₁ x)
    _ ≤ ∑ i : Fin 3, ‖scalarMomentum i (scalarPhysicalFlux B f i) x‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin 3, 3*C := Finset.sum_le_sum fun i _ => hTerm i
    _ = _ := by norm_num [C]; ring

end PeriodicAcoustic.Class66
