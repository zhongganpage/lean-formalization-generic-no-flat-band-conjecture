import PeriodicAcoustic.Class70OpticalInverseStripBound
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Scaling the exact period-one medium chart to the intermediate carrier. -/

noncomputable section

open Set

namespace PeriodicAcoustic.R093

open Class70

def scaleLongitude (F : ℂ → ℂ) (Q : ℕ) (z : ℂ) : ℂ := F ((Q : ℂ)*z)/(Q : ℂ)

/-- An analytic positive period-one medium gives a prepared inverse on a
strip of width `b/Q`, with derivative bounds independent of the carrier. -/
theorem exists_preparedInverseStrip {a m M : ℝ} (ha : 0 < a) (hm : 0 < m) (_hM : 0 < M)
    {J : ℝ → ℝ} (C : AxialOpticalChart J) (A : ℂ → ℂ)
    (hAna : AnalyticOnNhd ℂ A (opticalStrip a))
    (hLower : ∀ z ∈ opticalStrip a, m ≤ (A z).re)
    (hUpper : ∀ z ∈ opticalStrip a, ‖A z‖ ≤ M)
    (hPeriodic : ∀ z ∈ opticalStrip a, ∀ n : ℤ, A (z+(n : ℂ)) = A z)
    (hReal : ∀ x : ℝ, A x = (J x : ℂ)) :
    ∃ b > 0, ∀ Q : ℕ, Q ≠ 0 → ∃ F z : ℂ → ℂ,
      RightInvOn z F (opticalStrip (b/(Q : ℝ))) ∧
      AnalyticOnNhd ℂ z (opticalStrip (b/(Q : ℝ))) ∧
      (∀ x : ℝ, (z (x : ℂ)).im = 0) ∧
      (∀ Z ∈ opticalStrip (b/(Q : ℝ)), z (Z+1) = z Z+1) ∧
      ∀ Z ∈ opticalStrip (b/(Q : ℝ)), m/M^2 ≤ (deriv z Z).re ∧ |(deriv z Z).re| ≤ 1/m := by
  obtain ⟨b,hb,⟨D⟩⟩ := exists_complexOpticalChart ha C A hAna
    (fun Z hZ => hm.trans_le (hLower Z hZ)) hPeriodic hReal
  refine ⟨b,hb,fun Q hQ => ?_⟩
  have hQr : 0 < (Q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hQ
  have hQc : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ
  let F := scaleLongitude D.forward Q
  let z := scaleLongitude D.inverse Q
  have hInto (Z : ℂ) (hZ : Z ∈ opticalStrip (b/(Q : ℝ))) : (Q : ℂ)*Z ∈ opticalStrip b := by
    apply abs_lt.mp
    have h : |Z.im| < b/(Q : ℝ) := abs_lt.mpr hZ
    rw [Complex.mul_im,Complex.natCast_re,Complex.natCast_im,zero_mul,add_zero,abs_mul,
      abs_of_nonneg hQr.le,mul_comm]
    exact (lt_div_iff₀ hQr).mp h
  have hDeriv (Z : ℂ) (hZ : Z ∈ opticalStrip (b/(Q : ℝ))) :
      HasDerivAt z (A (D.inverse ((Q : ℂ)*Z)))⁻¹ Z := by
    have hLin : HasDerivAt (fun W : ℂ => (Q : ℂ)*W) (Q : ℂ) Z := by
      simpa only [mul_one,id_eq] using (hasDerivAt_id Z).const_mul (Q : ℂ)
    have h := ((D.inverse_deriv _ (hInto Z hZ)).comp Z hLin).div_const (Q : ℂ)
    change HasDerivAt (fun W : ℂ => D.inverse ((Q : ℂ)*W)/(Q : ℂ)) (A (D.inverse ((Q : ℂ)*Z)))⁻¹ Z
    simpa only [Function.comp_def,mul_div_cancel_right₀ _ hQc] using h
  refine ⟨F,z,?_,?_,?_,?_,?_⟩
  · intro Z hZ
    change scaleLongitude D.forward Q (scaleLongitude D.inverse Q Z) = Z
    unfold scaleLongitude
    have hCancel (y : ℂ) : (Q : ℂ)*(y/(Q : ℂ)) = y := by field_simp [hQc]
    rw [hCancel,D.right_inverse (hInto Z hZ),mul_div_cancel_left₀ _ hQc]
  · have hD : DifferentiableOn ℂ z (opticalStrip (b/(Q : ℝ))) :=
      fun Z hZ => (hDeriv Z hZ).differentiableAt.differentiableWithinAt
    exact hD.analyticOnNhd (isOpen_opticalStrip _)
  · intro x
    change (D.inverse ((Q : ℂ)*(x : ℂ))/(Q : ℂ)).im = 0
    rw [show (Q : ℂ)*(x : ℂ) = (((Q : ℝ)*x : ℝ) : ℂ) by push_cast; rfl,
      D.inverse_real]
    rw [show (Q : ℂ) = ((Q : ℝ) : ℂ) by push_cast; rfl,← Complex.ofReal_div,Complex.ofReal_im]
  · intro Z hZ
    have h := D.inverse_add_int ((Q : ℂ)*Z) (hInto Z hZ) (Q : ℤ)
    simp only [Int.cast_natCast] at h
    change D.inverse ((Q : ℂ)*(Z+1))/(Q : ℂ) = D.inverse ((Q : ℂ)*Z)/(Q : ℂ)+1
    rw [mul_add,mul_one,h,add_div,div_self hQc]
  · intro Z hZ
    let V := A (D.inverse ((Q : ℂ)*Z))
    have hvL : m ≤ V.re := hLower _ (D.inverse_into (hInto Z hZ))
    have hvH : ‖V‖ ≤ M := hUpper _ (D.inverse_into (hInto Z hZ))
    have hNorm : 0 < ‖V‖ := hm.trans_le (hvL.trans ((le_abs_self _).trans (Complex.abs_re_le_norm V)))
    have hVnorm : m ≤ ‖V‖ := hvL.trans ((le_abs_self _).trans (Complex.abs_re_le_norm V))
    rw [(hDeriv Z hZ).deriv]
    change m/M^2 ≤ V⁻¹.re ∧ |V⁻¹.re| ≤ 1/m
    constructor
    · rw [Complex.inv_re,Complex.normSq_eq_norm_sq]
      exact div_le_div₀ (hm.le.trans hvL) hvL (sq_pos_of_pos hNorm) (pow_le_pow_left₀ hNorm.le hvH 2)
    · refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_inv,one_div]
      exact inv_anti₀ hm hVnorm

end PeriodicAcoustic.R093
