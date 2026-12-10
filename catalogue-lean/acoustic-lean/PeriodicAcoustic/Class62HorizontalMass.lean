import PeriodicAcoustic.Class62PhysicalSignedLower
import PeriodicAcoustic.Class65HorizontalParseval

/-! Reexpress the five physical signed pair weights through the horizontal
Fourier fibers at each fixed axial and vertical label. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class62

open Class59 Class65

/-- The vertical index is first, so the inner Fourier sum measures one
horizontal row. -/
def verticalHorizontalEquiv : ℤ × ℤ ≃ TransverseMode where
  toFun p := ![p.2,p.1]
  invFun m := (m 1,m 0)
  left_inv := by rintro ⟨r,m⟩; rfl
  right_inv := by
    intro m
    funext j
    fin_cases j <;> rfl

theorem axialL2Projection_norm_sq_eq_horizontal (f : CellL2) (n : ℤ) :
    ‖axialL2Projection n f‖ ^ 2 =
      ∑' r : ℤ, ‖horizontalFourierRow f n r‖ ^ 2 := by
  let c (m : TransverseMode) := ‖mFourierCoeff f (Fin.cons n m)‖ ^ 2
  have hc : Summable c := (hasSum_sq_mFourierCoeff f).summable.comp_injective
    (fun _ _ h => by simpa only [Fin.tail_cons] using congrArg Fin.tail h)
  rw [physicalAxialRow_norm_sq]
  change (∑' m, c m) = _
  rw [← verticalHorizontalEquiv.tsum_eq c]
  have hs : Summable (fun p : ℤ × ℤ => c (verticalHorizontalEquiv p)) :=
    hc.comp_injective verticalHorizontalEquiv.injective
  rw [hs.tsum_prod]
  apply tsum_congr
  intro r
  rw [horizontalFourierRow_norm_sq]
  apply tsum_congr
  intro m
  rfl

theorem signedCorePhysical_eq_horizontal (f : CellL2) :
    signedCorePhysical f =
      ∑ n ∈ signedCoreLabels, ((signedWeightMilli n : ℝ) / 1000) *
        ∑' r : ℤ, ‖horizontalFourierRow f n r‖ ^ 2 := by
  unfold signedCorePhysical
  simp only [axialL2Projection_norm_sq_eq_horizontal]

theorem signedCoreHorizontal_add_exterior_le_neg_secondCenter_of_kernel
    (e : ℝ) (β : TransversePhase) (u : formGraph 0) (hu : normalizedPencil e β u = 0) :
    (∑ n ∈ signedCoreLabels, ((signedWeightMilli n : ℝ) / 1000) *
      ∑' r : ℤ, ‖horizontalFourierRow (formGraphValue 0 u) n r‖ ^ 2) +
      axialExteriorTail 5 (formGraphValue 0 u) ≤ -secondCenterPairing u := by
  have h := signedCorePhysical_add_exterior_le_dividedSignedForm_sub_secondCenter e β u
  rwa [signedCorePhysical_eq_horizontal, show dividedSignedForm e β u = 0 by
    simp [dividedSignedForm, hu], zero_sub] at h

end PeriodicAcoustic.Class62

