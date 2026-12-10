import PeriodicAcoustic.Class62RemovedCenterEntries
import PeriodicAcoustic.Class59FiniteSignedIntegrals

/-! The removed center terms are the exact polarized physical axial
couplings, with their integral representation. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class62

open Class37 Class59

attribute [local instance] circleHaarMeasureSpace

/-- The Hermitian physical contribution of the four lag-two center links. -/
def secondCenterPairing (u : formGraph 0) : ℝ :=
  (∑ i : RetainedRow, ∑ j : RetainedRow,
    let r := retainedLabel i
    let m := retainedLabel j
    if (axialCenter r ∨ axialCenter m) ∧ (r - m = 2 ∨ r - m = -2) then
      signedMomentumFactor r m * axialMaterialSlicePair r m u u
    else 0).re

theorem secondCenterPairing_continuous : Continuous secondCenterPairing := by
  unfold secondCenterPairing
  refine Complex.continuous_re.comp (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => ?_)
  let r := retainedLabel i
  let m := retainedLabel j
  change Continuous (fun u : formGraph 0 =>
    if (axialCenter r ∨ axialCenter m) ∧ (r - m = 2 ∨ r - m = -2) then
      signedMomentumFactor r m * axialMaterialSlicePair r m u u else 0)
  split
  · have hP (n k : ℤ) : Continuous (fun u : formGraph 0 =>
        inner ℂ (axialProjection n u) (normalizedPencil 0 0 (axialProjection k u))) :=
      (axialProjection n).continuous.inner ((normalizedPencil 0 0).continuous.comp (axialProjection k).continuous)
    simp_rw [← normalizedPencil_signed_projectedPair_eq 0 0 r m]
    exact ((continuous_const.mul (hP r m)).sub
      (continuous_const.mul (Complex.continuous_conj.comp (hP m r)))).div_const _
  · exact continuous_const

private theorem secondCenter_integrable_entry (f : CellL2) (r m : ℤ) :
    Integrable (fun y : Class43.TransverseCell =>
      conj (rowAmplitude f y r) * secondCenterEntry y r m * rowAmplitude f y m) volume := by
  let A : C(Class43.TransverseCell, ℂ) :=
    ⟨fun y => secondCenterEntry y r m, by
      unfold secondCenterEntry
      split
      · exact continuous_const.mul (axialSliceFourierCoeff_continuous Class49.alpha
          Class49.rawSign_alpha_continuous (r-m))
      · exact continuous_const⟩
  have h := (L2.integrable_inner (𝕜 := ℂ) (transverseSectorForcing r f) (transverseSectorForcing m f)).bdd_mul
    A.continuous.aestronglyMeasurable (Eventually.of_forall A.norm_coe_le_norm)
  refine h.congr (Eventually.of_forall fun y => ?_)
  change secondCenterEntry y r m * inner ℂ (rowAmplitude f y r) (rowAmplitude f y m) = _
  rw [RCLike.inner_apply']
  ring

theorem secondCenterQuadratic_physical_integrable (f : CellL2) :
    Integrable (fun y : Class43.TransverseCell => secondCenterQuadratic y (rowAmplitude f y)) volume := by
  unfold secondCenterQuadratic
  exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
    secondCenter_integrable_entry f (retainedLabel i) (retainedLabel j)))

theorem secondCenterPairing_eq_integral (u : formGraph 0) :
    secondCenterPairing u =
      (∫ y : Class43.TransverseCell,
        secondCenterQuadratic y (rowAmplitude (formGraphValue 0 u) y)).re := by
  unfold secondCenterPairing secondCenterQuadratic
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
    secondCenter_integrable_entry (formGraphValue 0 u) (retainedLabel i) (retainedLabel j)))]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ =>
    secondCenter_integrable_entry (formGraphValue 0 u) (retainedLabel i) (retainedLabel j))]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only
  simp only [secondCenterEntry]
  split
  · rw [axialMaterialSlicePair, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    unfold fullSignedAxialEntry rowAmplitude
    ring
  · simp

end PeriodicAcoustic.Class62

