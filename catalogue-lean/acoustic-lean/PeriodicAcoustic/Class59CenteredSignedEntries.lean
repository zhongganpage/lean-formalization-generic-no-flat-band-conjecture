import PeriodicAcoustic.Class59RetainedSignedMatrix

/-! Every signed entry touching a center row belongs to the retained
eight-row block, including the two exact center diagonals. -/

noncomputable section

open Matrix UnitAddTorus

namespace PeriodicAcoustic.Class59

def axialCenter (r : ℤ) : Prop := r = -1 ∨ r = 0

instance (r : ℤ) : Decidable (axialCenter r) :=
  inferInstanceAs (Decidable (r = -1 ∨ r = 0))

def fullSignedAxialEntry (y : Class43.TransverseCell) (r m : ℤ) : ℂ :=
  signedMomentumFactor r m*Class37.axialSliceFourierCoeff Class49.alpha y (r-m)

def centeredSignedEntry (y : Class43.TransverseCell) (r m : ℤ) : ℂ :=
  if axialCenter r ∨ axialCenter m then fullSignedAxialEntry y r m else 0

private theorem axialSliceFourierCoeff_zero_far (y : Class43.TransverseCell) (r : ℤ)
    (h : r < -2 ∨ 2 < r) :
    Class37.axialSliceFourierCoeff Class49.alpha y r = 0 := by
  rw [Class56.axialSliceFourierCoeff_alpha_explicit]
  split_ifs <;> first | omega | simp

theorem centeredSignedEntry_zero_outside_left (y : Class43.TransverseCell) (r m : ℤ)
    (hr : r < -4 ∨ 4 ≤ r) : centeredSignedEntry y r m = 0 := by
  unfold centeredSignedEntry
  split
  · rename_i h
    unfold axialCenter at h
    have hm : m = -1 ∨ m = 0 := by omega
    unfold fullSignedAxialEntry
    rw [axialSliceFourierCoeff_zero_far y _ (by omega),mul_zero]
  · rfl

theorem centeredSignedEntry_zero_outside_right (y : Class43.TransverseCell) (r m : ℤ)
    (hm : m < -4 ∨ 4 ≤ m) : centeredSignedEntry y r m = 0 := by
  unfold centeredSignedEntry
  split
  · rename_i h
    unfold axialCenter at h
    have hr : r = -1 ∨ r = 0 := by omega
    unfold fullSignedAxialEntry
    rw [axialSliceFourierCoeff_zero_far y _ (by omega),mul_zero]
  · rfl

theorem axialCenter_retainedLabel (i : RetainedRow) :
    axialCenter (retainedLabel i) ↔ i.1 = 0 := by
  have h : ∀ i : RetainedRow, axialCenter (retainedLabel i) ↔ i.1 = 0 := by
    decide +kernel
  exact h i

/-- The exact center diagonal and all center crossings make up the
centered part of the retained matrix. -/
theorem retainedCenterPart_eq_centeredSignedEntry (y : Class43.TransverseCell)
    (i j : RetainedRow) :
    (diagonal (fun i : RetainedRow => if i.1 = 0 then (Class56.axialAverage y : ℂ) else 0)) i j +
      retainedCenterEntries y i j =
    centeredSignedEntry y (retainedLabel i) (retainedLabel j) := by
  by_cases h : i = j
  · subst j
    by_cases hi : i.1 = 0
    · have hc := (axialCenter_retainedLabel i).mpr hi
      have hFactor : signedMomentumFactor (retainedLabel i) (retainedLabel i) = 1 := by
        unfold axialCenter at hc
        rcases hc with he | he <;>
          norm_num [he,signedMomentumFactor_diagonal,axialMomentumReal]
      simp [retainedCenterEntries,centeredSignedEntry,fullSignedAxialEntry,hi,hc,hFactor,
        Class56.axialSliceFourierCoeff_alpha_explicit]
    · simp [retainedCenterEntries,centeredSignedEntry,axialCenter_retainedLabel,hi]
  · simp [retainedCenterEntries,centeredSignedEntry,fullSignedAxialEntry,h,axialCenter_retainedLabel]

end PeriodicAcoustic.Class59
