import PeriodicAcoustic.Class66MatchedPerturbation
import PeriodicAcoustic.Class36FirstMomentBudget
import PeriodicAcoustic.Class38DegreeTwoBudget
import Mathlib.Analysis.PSeries

/-! The material error needs only the axial fourth derivative.
The transverse supremum is taken after the one-dimensional Fourier
transform and the resulting second moment is summable. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class66

open Class37 Class43

private theorem smooth_iterate_axialDeriv (d : Cell → ℝ)
    (hd : SmoothPeriodicScalar (fun x => (d x : ℂ))) (k : ℕ) :
    SmoothPeriodicScalar (fun x => (((realCoordinateDeriv 0)^[k] d x : ℝ) : ℂ)) := by
  induction k with
  | zero => exact hd
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rw [← coordinateDeriv_ofReal _ ih]
    exact ih.coordinateDerivative 0

private theorem axialSliceFourierCoeff_iterate_axialDeriv (d : Cell → ℝ)
    (hd : SmoothPeriodicScalar (fun x => (d x : ℂ))) (k : ℕ) (j : ℤ) (y : TransverseCell) :
    axialSliceFourierCoeff ((realCoordinateDeriv 0)^[k] d) y j =
      ((((2*Real.pi*(j : ℝ) : ℝ) : ℂ)*Complex.I)^k) * axialSliceFourierCoeff d y j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Class36.axialSliceFourierCoeff_realCoordinateDeriv _
      (smooth_iterate_axialDeriv d hd k), ih, pow_succ]
    ring

def axialFourthDecay (j : ℤ) : ℝ := if j = 0 then 1 else 1/|(j : ℝ)|^4

theorem axialFourthDecay_nonneg (j : ℤ) : 0 ≤ axialFourthDecay j := by
  unfold axialFourthDecay
  split <;> positivity

/-- Zeroth and fourth axial derivative suprema bound the exact slice
Fourier envelope without a transverse Fourier loss. -/
theorem axialSliceEnvelope_le_fourthDecay (d : Cell → ℝ)
    (hd : SmoothPeriodicScalar (fun x => (d x : ℂ))) (hC : Continuous d)
    (D : ℝ) (hD₀ : 0 ≤ D) (hD : ∀ x, |d x| ≤ D)
    (hD₄ : ∀ x, |(realCoordinateDeriv 0)^[4] d x| ≤ D) (j : ℤ) :
    axialSliceEnvelope d hC j ≤ D * axialFourthDecay j := by
  refine (ContinuousMap.norm_le _ (mul_nonneg hD₀ (axialFourthDecay_nonneg j))).2 ?_
  intro y
  change ‖axialSliceFourierCoeff d y j‖ ≤ D * axialFourthDecay j
  by_cases hj : j = 0
  · simpa [axialFourthDecay,hj] using Class38.norm_axialSliceFourierCoeff_le_cap d hD y j
  · have h := Class38.norm_axialSliceFourierCoeff_le_cap ((realCoordinateDeriv 0)^[4] d) hD₄ y j
    rw [axialSliceFourierCoeff_iterate_axialDeriv d hd 4 j y,
      norm_mul, norm_pow, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)*Real.pi)] at h
    have hJ : 0 < |(j : ℝ)| := abs_pos.mpr (by exact_mod_cast hj)
    have hπ : 1 ≤ (2 : ℝ)*Real.pi := by linarith [Real.two_le_pi]
    have hL : |(j : ℝ)| ≤ 2*Real.pi*|(j : ℝ)| := le_mul_of_one_le_left hJ.le hπ
    have h' := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hJ.le hL 4)
      (norm_nonneg (axialSliceFourierCoeff d y j))).trans h
    rw [axialFourthDecay, ite_eq_right hj, mul_one_div]
    exact (le_div_iff₀ (pow_pos hJ 4)).mpr (by simpa only [mul_comm] using h')

private theorem summable_matchedLagWeight_mul_axialFourthDecay (c θ₀ : ℝ)
    (hc : 0 < c) (hθ₀ : 0 < θ₀) :
    Summable fun j => matchedLagWeight c θ₀ j * axialFourthDecay j := by
  let C := 2+1/c+(1+θ₀^2)/(θ₀*c)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let F (j : ℤ) := if j = 0 then matchedLagWeight c θ₀ 0 else 0
  let G (j : ℤ) := C*(1/(j : ℝ)^2)
  have hF : Summable F := summable_of_ne_finset_zero (s := {0}) (fun j hj => by
    have hj' : j ≠ 0 := by simpa only [Finset.mem_singleton] using hj
    simp [F,hj'])
  have hG : Summable G :=
    (Real.summable_one_div_int_pow.mpr (show 1 < (2 : ℕ) by decide)).mul_left C
  apply (hF.add hG).of_nonneg_of_le (fun j => mul_nonneg (matchedLagWeight_nonneg hc hθ₀ j)
    (axialFourthDecay_nonneg j))
  intro j
  by_cases hj : j = 0
  · subst j
    simp [F,G,axialFourthDecay]
  · let x := |(j : ℝ)|
    have hx : 1 ≤ x := by dsimp only [x]; exact_mod_cast Int.one_le_abs hj
    have hxp : 0 < x := zero_lt_one.trans_le hx
    have hx₀ : 0 ≤ x := hxp.le
    have hsq : 1 ≤ x^2 := one_le_pow₀ hx
    have hX : x ≤ x^2 := by simpa only [pow_two] using le_mul_of_one_le_right hx₀ hx
    have hW : matchedLagWeight c θ₀ j ≤ C*x^2 := by
      have h₁ : (2:ℝ) ≤ 2*x^2 := le_mul_of_one_le_right zero_le_two hsq
      have h₂ : x/c ≤ x^2/c := div_le_div_of_nonneg_right hX hc.le
      have h₃ : (x^2+θ₀^2)/(θ₀*c) ≤ (x^2+θ₀^2*x^2)/(θ₀*c) :=
        div_le_div_of_nonneg_right
          (add_le_add le_rfl (le_mul_of_one_le_right (sq_nonneg _) hsq)) (mul_nonneg hθ₀.le hc.le)
      calc
        _ ≤ 2*x^2 + x^2/c + (x^2+θ₀^2*x^2)/(θ₀*c) := add_le_add (add_le_add h₁ h₂) h₃
        _ = _ := by dsimp only [C]; ring
    change _ ≤ F j + G j
    rw [show F j = 0 by simp [F,hj], zero_add, axialFourthDecay, ite_eq_right hj]
    change _ * (1/x^4) ≤ C*(1/(j : ℝ)^2)
    have hAbs : (j : ℝ)^2 = x^2 := (sq_abs _).symm
    rw [hAbs]
    calc
      _ ≤ (C*x^2)*(1/x^4) := mul_le_mul_of_nonneg_right hW (by positivity)
      _ = _ := by field_simp [hxp.ne']

/-- The first two weighted moments of the perturbation envelope have a
single bound linear in the common zeroth/fourth axial derivative cap. -/
theorem exists_axialSliceEnvelope_weighted_budget (c θ₀ : ℝ)
    (hc : 0 < c) (hθ₀ : 0 < θ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (d : Cell → ℝ) (_hd : SmoothPeriodicScalar (fun x => (d x : ℂ)))
      (hC : Continuous d) (D : ℝ), 0 ≤ D → (∀ x, |d x| ≤ D) →
      (∀ x, |(realCoordinateDeriv 0)^[4] d x| ≤ D) →
      Summable (fun j => matchedLagWeight c θ₀ j * axialSliceEnvelope d hC j) ∧
        (∑' j, matchedLagWeight c θ₀ j * axialSliceEnvelope d hC j) ≤ K*D := by
  let W (j : ℤ) := matchedLagWeight c θ₀ j * axialFourthDecay j
  have hW (j : ℤ) : 0 ≤ W j := mul_nonneg (matchedLagWeight_nonneg hc hθ₀ j) (axialFourthDecay_nonneg j)
  have hs : Summable W := summable_matchedLagWeight_mul_axialFourthDecay c θ₀ hc hθ₀
  refine ⟨∑' j, W j, tsum_nonneg hW, ?_⟩
  intro d hd hC D hD₀ hD hD₄
  let V (j : ℤ) := matchedLagWeight c θ₀ j * axialSliceEnvelope d hC j
  have hV (j : ℤ) : 0 ≤ V j :=
    mul_nonneg (matchedLagWeight_nonneg hc hθ₀ j) (axialSliceEnvelope_nonneg d hC j)
  have hLe (j : ℤ) : V j ≤ W j*D :=
    (mul_le_mul_of_nonneg_left (axialSliceEnvelope_le_fourthDecay d hd hC D hD₀ hD hD₄ j)
      (matchedLagWeight_nonneg hc hθ₀ j)).trans_eq (by dsimp only [W]; ring)
  have hVs := (hs.mul_right D).of_nonneg_of_le hV hLe
  exact ⟨hVs, (hVs.tsum_le_tsum hLe (hs.mul_right D)).trans_eq (tsum_mul_right)⟩

end PeriodicAcoustic.Class66
