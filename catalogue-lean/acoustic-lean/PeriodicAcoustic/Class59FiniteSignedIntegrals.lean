import PeriodicAcoustic.Class59FinitePhysicalSignedForm
import PeriodicAcoustic.Class59CenteredSignedEntries
import PeriodicAcoustic.Class59MaterialPhysicalPair
import PeriodicAcoustic.Class59PhysicalBlockOperator

/-! Exact transverse integrals of the finite physical signed form and the
literal retained quadratic form. -/

noncomputable section

open Filter Matrix MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix

namespace PeriodicAcoustic.Class59

open Class35 Class37

attribute [local instance] circleHaarMeasureSpace

def rowAmplitude (f : CellL2) (y : Class43.TransverseCell) (r : ℤ) : ℂ :=
  transverseSectorForcing r f y

private theorem physicalSignedIntegrand_entry_integrable (f : CellL2) (r m : ℤ) :
    Integrable (fun y : Class43.TransverseCell =>
      conj (rowAmplitude f y r)*fullSignedAxialEntry y r m*rowAmplitude f y m) volume := by
  let A : C(Class43.TransverseCell,ℂ) :=
    ⟨fun y => fullSignedAxialEntry y r m,
      continuous_const.mul (axialSliceFourierCoeff_continuous Class49.alpha
        Class49.rawSign_alpha_continuous (r-m))⟩
  have h := (L2.integrable_inner (𝕜 := ℂ) (transverseSectorForcing r f) (transverseSectorForcing m f)).bdd_mul
    A.continuous.aestronglyMeasurable (Eventually.of_forall A.norm_coe_le_norm)
  refine h.congr (Eventually.of_forall fun y => ?_)
  change fullSignedAxialEntry y r m * inner ℂ (rowAmplitude f y r) (rowAmplitude f y m) = _
  rw [RCLike.inner_apply']
  ring

theorem physicalSignedIntegrand_integrable (f : CellL2) (J : Finset ℤ) :
    Integrable (fun y : Class43.TransverseCell =>
      ∑ r ∈ J, ∑ m ∈ J, conj (rowAmplitude f y r)*fullSignedAxialEntry y r m*rowAmplitude f y m) volume :=
  integrable_finsetSum _ (fun r _ => integrable_finsetSum _ (fun m _ =>
    physicalSignedIntegrand_entry_integrable f r m))

theorem dividedSignedForm_eq_integral_finiteAxial (e : ℝ) (β : TransversePhase)
    (J : Finset ℤ) (u : formGraph 0)
    (hu : AxialL2SupportedOn (J : Set ℤ) (formGraphValue 0 u)) :
    dividedSignedForm e β u =
      (∫ y : Class43.TransverseCell, ∑ r ∈ J, ∑ m ∈ J,
        conj (rowAmplitude (formGraphValue 0 u) y r)*fullSignedAxialEntry y r m*
          rowAmplitude (formGraphValue 0 u) y m).re := by
  rw [dividedSignedForm_eq_finiteAxial e β J u hu,
    integral_finsetSum _ (fun r _ => integrable_finsetSum _ (fun m _ =>
      physicalSignedIntegrand_entry_integrable (formGraphValue 0 u) r m))]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  rw [integral_finsetSum _ (fun m _ => physicalSignedIntegrand_entry_integrable (formGraphValue 0 u) r m)]
  apply Finset.sum_congr rfl
  intro m _
  rw [axialMaterialSlicePair,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  unfold fullSignedAxialEntry rowAmplitude
  ring

def retainedPhysicalIntegrand (f : CellL2) (y : Class43.TransverseCell) : ℂ :=
  let v := fun i : RetainedRow => rowAmplitude f y (retainedLabel i)
  star v ⬝ᵥ (retainedSignedMatrix y *ᵥ v)

theorem retainedPhysicalIntegrand_integrable (f : CellL2) :
    Integrable (retainedPhysicalIntegrand f) volume := by
  have h := transverseMaterialSymbol_pairing_integrable (retainedComplexCoefficient 0)
    (fun k => retainedComplexCoefficient (resonantShift k)) (retainedPhysicalFourier f) (retainedPhysicalFourier f)
  unfold retainedPhysicalIntegrand rowAmplitude retainedLabel
  simpa only [retainedMaterialSymbol_eq,transversePhysicalRow_retainedPhysicalFourier] using h

theorem retainedPhysicalPairing_eq_integral (f : CellL2) :
    retainedPhysicalPairing f = (∫ y : Class43.TransverseCell, retainedPhysicalIntegrand f y).re := by
  unfold retainedPhysicalPairing
  rw [← inner_conj_symm (𝕜 := ℂ),Complex.conj_re,retainedFourierOperator_pairing_eq_integral]
  simp only [retainedPhysicalIntegrand,rowAmplitude,retainedLabel,transversePhysicalRow_retainedPhysicalFourier]

end PeriodicAcoustic.Class59
