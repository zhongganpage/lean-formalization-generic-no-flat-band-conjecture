import PeriodicAcoustic.Class48SignedRows
import PeriodicAcoustic.Class48SignedRowFactor
import PeriodicAcoustic.Class48FrozenProfile

/-! The physical degree-two axial entries are controlled by the exact
signed row envelope at imaginary height 3π/2. -/

noncomputable section

open Set UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class48

open Class31 Class37 Class38 Class39 Class43

attribute [local instance] circleHaarMeasureSpace

def certificateHeight : ℝ := 3*Real.pi/2

theorem certificateHeight_pos : 0 < certificateHeight := by unfold certificateHeight; positivity

theorem halfShiftRowMomentum_signed (r : ℤ) :
    halfShiftSign r*halfShiftRowMomentum r = Real.pi*signedRowOddMomentum r := by
  cases r with
  | ofNat n =>
    simp [halfShiftSign,halfShiftRowMomentum,signedRowOddMomentum,oddMomentum]
    ring
  | negSucc n =>
    have hn : ¬ 0 ≤ Int.negSucc n := by omega
    simp [halfShiftSign,halfShiftRowMomentum,signedRowOddMomentum,oddMomentum,hn,Int.cast_negSucc]
    ring

theorem signedRowOddMomentum_ge_one (r : ℤ) : 1 ≤ signedRowOddMomentum r := by
  unfold signedRowOddMomentum oddMomentum
  push_cast
  linarith only [show 0 ≤ 2*(signedRowHalfIndex r:ℝ) by positivity]

private theorem signedRowFactor_sameHalf_norm {r m : ℤ} (h : 0 ≤ r ↔ 0 ≤ m) :
    ‖signedRowFactor (halfShiftSign r) (halfShiftSign m)
      (halfShiftRowMomentum r) (halfShiftRowMomentum m) certificateHeight‖ =
      certificateHeight*Real.pi*(signedRowOddMomentum r+signedRowOddMomentum m) := by
  have hs : halfShiftSign r = halfShiftSign m := by simp only [halfShiftSign,h]
  rw [← hs,signedRowFactor_sameSign,Complex.norm_real,Real.norm_eq_abs]
  have he : halfShiftSign r*certificateHeight*(halfShiftRowMomentum r+halfShiftRowMomentum m) =
      certificateHeight*Real.pi*(signedRowOddMomentum r+signedRowOddMomentum m) := by
    rw [show halfShiftSign r*certificateHeight*(halfShiftRowMomentum r+halfShiftRowMomentum m) =
      certificateHeight*(halfShiftSign r*halfShiftRowMomentum r+halfShiftSign r*halfShiftRowMomentum m) by ring,
      halfShiftRowMomentum_signed r,hs,halfShiftRowMomentum_signed m]
    ring
  rw [he,abs_of_nonneg (by positivity [certificateHeight_pos, signedRowOddMomentum_pos r, signedRowOddMomentum_pos m])]

private theorem signedRowFactor_opposing_norm {r m : ℤ} (h : ¬ (0 ≤ r ↔ 0 ≤ m)) :
    ‖signedRowFactor (halfShiftSign r) (halfShiftSign m)
      (halfShiftRowMomentum r) (halfShiftRowMomentum m) certificateHeight‖ =
      |certificateHeight^2-halfShiftRowMomentum r*halfShiftRowMomentum m| := by
  have hs : halfShiftSign m = -halfShiftSign r := by
    by_cases hr : 0 ≤ r
    · have hm : ¬ 0 ≤ m := fun hm => h (iff_of_true hr hm)
      simp only [halfShiftSign,ite_eq_left hr,ite_eq_right hm]
    · have hm : 0 ≤ m := by by_contra hm; exact h (iff_of_false hr hm)
      simp only [halfShiftSign,ite_eq_right hr,ite_eq_left hm,neg_neg]
  rw [hs,signedRowFactor_opposingSign,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_mul,abs_halfShiftSign,one_mul]

private theorem opposingMomentum_lag_one {r m : ℤ} (hs : ¬ (0 ≤ r ↔ 0 ≤ m))
    (h : (r-m).natAbs = 1) : halfShiftRowMomentum r*halfShiftRowMomentum m = -Real.pi^2 := by
  have hAbs : |r-m| = (1:ℤ) := by rw [← Int.natCast_natAbs,h]; rfl
  have he : (r = -1 ∧ m = 0) ∨ (r = 0 ∧ m = -1) := by
    rcases (abs_eq (show (0:ℤ) ≤ 1 by decide)).mp hAbs with h₁ | h₂ <;> omega
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> (norm_num [halfShiftRowMomentum]; ring)

private theorem opposingMomentum_lag_two {r m : ℤ} (hs : ¬ (0 ≤ r ↔ 0 ≤ m))
    (h : (r-m).natAbs = 2) : halfShiftRowMomentum r*halfShiftRowMomentum m = -(3*Real.pi^2) := by
  have hAbs : |r-m| = (2:ℤ) := by rw [← Int.natCast_natAbs,h]; rfl
  have he : (r = -2 ∧ m = 0) ∨ (r = -1 ∧ m = 1) ∨
      (r = 0 ∧ m = -2) ∨ (r = 1 ∧ m = -1) := by
    rcases (abs_eq (show (0:ℤ) ≤ 2 by decide)).mp hAbs with h₁ | h₂ <;> omega
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    (norm_num [halfShiftRowMomentum]; ring)

/-- The material norm caps for off-diagonal axial lags. -/
def degreeTwoLagCap (j : ℤ) : ℝ :=
  if j.natAbs = 1 then 9/40 else if j.natAbs = 2 then 11/50 else 0

theorem signedRowFactor_mul_lagCap (r m : ℤ) :
    ‖signedRowFactor (halfShiftSign r) (halfShiftSign m)
      (halfShiftRowMomentum r) (halfShiftRowMomentum m) certificateHeight‖ * degreeTwoLagCap (r-m) =
      certificateHeight*Real.pi*signedRowEdge r m := by
  by_cases h₁ : (r-m).natAbs = 1
  · rw [signedRowEdge_lag_one h₁]
    simp only [degreeTwoLagCap,h₁,ite_true]
    by_cases hs : 0 ≤ r ↔ 0 ≤ m
    · rw [ite_eq_left hs,signedRowFactor_sameHalf_norm hs]
      ring
    · rw [ite_eq_right hs,signedRowFactor_opposing_norm hs,opposingMomentum_lag_one hs h₁,
        abs_of_nonneg (by linarith only [sq_nonneg certificateHeight,sq_nonneg Real.pi])]
      unfold certificateHeight
      ring
  · by_cases h₂ : (r-m).natAbs = 2
    · rw [signedRowEdge_lag_two h₂]
      simp only [degreeTwoLagCap,h₂,show (2 : ℕ) ≠ 1 by decide,ite_true,ite_false]
      by_cases hs : 0 ≤ r ↔ 0 ≤ m
      · rw [ite_eq_left hs,signedRowFactor_sameHalf_norm hs]
        ring
      · rw [ite_eq_right hs,signedRowFactor_opposing_norm hs,opposingMomentum_lag_two hs h₂,
          abs_of_nonneg (by linarith only [sq_nonneg certificateHeight,sq_nonneg Real.pi])]
        unfold certificateHeight
        ring
    · simp only [degreeTwoLagCap,h₁,h₂,ite_false,signedRowEdge_zero_of_other_lag h₁ h₂,mul_zero]

/-- The literal profile has the lag cap needed on each matrix entry. -/
theorem frozenProfile_slice_norm_le_lagCap (y : TransverseCell) {n : ℤ} (hn : n ≠ 0) :
    ‖axialSliceFourierCoeff frozenProfile y n‖ ≤ degreeTwoLagCap n := by
  obtain ⟨_,h₁,h₂,hzero⟩ := frozenProfile_axialSlice_fourier_caps y n
  by_cases hn₁ : n.natAbs = 1
  · simp only [degreeTwoLagCap,hn₁,ite_true]
    apply h₁
    rw [← Int.natCast_natAbs,hn₁]
    rfl
  · by_cases hn₂ : n.natAbs = 2
    · simp only [degreeTwoLagCap,hn₂,show (2 : ℕ) ≠ 1 by decide,ite_true,ite_false]
      apply h₂
      rw [← Int.natCast_natAbs,hn₂]
      rfl
    · have hn₀ : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
      have hgt : 2 < |n| := by rw [← Int.natCast_natAbs]; omega
      simp only [degreeTwoLagCap,hn₁,hn₂,ite_false,hzero hgt,norm_zero,le_refl]

end PeriodicAcoustic.Class48
