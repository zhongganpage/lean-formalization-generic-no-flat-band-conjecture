import PeriodicAcoustic.Class65FinitePhysicalSignedForm
import PeriodicAcoustic.Class59FiniteSignedIntegrals

/-! Exact transverse integrals of the finite physical signed form and the
literal quadratic form at either Class 65 height. -/

noncomputable section

open Filter Matrix MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix

namespace PeriodicAcoustic.Class65.DetuningRegime

open Class35 Class37
open Class59 (rowAmplitude TransversePhase axialMaterialSlicePair)

variable (p : DetuningRegime)

attribute [local instance] circleHaarMeasureSpace

theorem physicalSignedIntegrand_entry_integrable (f : CellL2) (r m : ℤ) :
    Integrable (fun y : Class43.TransverseCell =>
      conj (rowAmplitude f y r)*p.signedAxialEntry y r m*rowAmplitude f y m) volume := by
  let A : C(Class43.TransverseCell,ℂ) :=
    ⟨fun y => p.signedAxialEntry y r m,
      continuous_const.mul (axialSliceFourierCoeff_continuous Class49.alpha
        Class49.rawSign_alpha_continuous (r-m))⟩
  have h := (L2.integrable_inner (𝕜 := ℂ) (transverseSectorForcing r f) (transverseSectorForcing m f)).bdd_mul
    A.continuous.aestronglyMeasurable (Eventually.of_forall A.norm_coe_le_norm)
  refine h.congr (Eventually.of_forall fun y => ?_)
  change p.signedAxialEntry y r m * inner ℂ (rowAmplitude f y r) (rowAmplitude f y m) = _
  rw [RCLike.inner_apply']
  ring

theorem physicalSignedIntegrand_integrable (f : CellL2) (J : Finset ℤ) :
    Integrable (fun y : Class43.TransverseCell =>
      ∑ r ∈ J, ∑ m ∈ J, conj (rowAmplitude f y r)*p.signedAxialEntry y r m*rowAmplitude f y m) volume :=
  integrable_finsetSum _ (fun r _ => integrable_finsetSum _ (fun m _ =>
    p.physicalSignedIntegrand_entry_integrable f r m))

theorem dividedSignedForm_eq_integral_finiteAxial (e : ℝ) (β : TransversePhase)
    (J : Finset ℤ) (u : formGraph 0)
    (hu : AxialL2SupportedOn (J : Set ℤ) (formGraphValue 0 u)) :
    p.dividedSignedForm e β u =
      (∫ y : Class43.TransverseCell, ∑ r ∈ J, ∑ m ∈ J,
        conj (rowAmplitude (formGraphValue 0 u) y r)*p.signedAxialEntry y r m*
          rowAmplitude (formGraphValue 0 u) y m).re := by
  rw [p.dividedSignedForm_eq_finiteAxial e β J u hu,
    integral_finsetSum _ (fun r _ => integrable_finsetSum _ (fun m _ =>
      p.physicalSignedIntegrand_entry_integrable (formGraphValue 0 u) r m))]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  rw [integral_finsetSum _ (fun m _ => p.physicalSignedIntegrand_entry_integrable (formGraphValue 0 u) r m)]
  apply Finset.sum_congr rfl
  intro m _
  rw [axialMaterialSlicePair,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  unfold signedAxialEntry rowAmplitude
  ring

end PeriodicAcoustic.Class65.DetuningRegime
