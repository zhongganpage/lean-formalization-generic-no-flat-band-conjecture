import PeriodicAcoustic.MassWeightedFiniteTrials
import PeriodicAcoustic.MassWeightedOmission
import PeriodicAcoustic.ExteriorFourierTrials
import PeriodicAcoustic.SchurTrialConvergence

/-! At an omitting complex phase, the mass-weighted Schur test has passing
finite physical right and adjoint-left trial columns. -/

noncomputable section

open Filter UnitAddTorus ContinuousLinearMap
open scoped Topology

namespace PeriodicAcoustic.ComplexResidual

attribute [local instance] circleHaarMeasureSpace

private theorem tendsto_comp_maps {I U V T : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup T] [NormedSpace ℂ T]
    {f : Filter I} {A : I → V →L[ℂ] T} {B : I → U →L[ℂ] V}
    {a : V →L[ℂ] T} {b : U →L[ℂ] V}
    (hA : Tendsto A f (𝓝 a)) (hB : Tendsto B f (𝓝 b)) :
    Tendsto (fun i => (A i).comp (B i)) f (𝓝 (a.comp b)) :=
  ((compL ℂ U V T).continuous₂.tendsto (a, b)).comp (hA.prodMk_nhds hB)

private theorem tendsto_adjoint_maps {I U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [CompleteSpace U] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {f : Filter I} {T : I → U →L[ℂ] V} {t : U →L[ℂ] V} (hT : Tendsto T f (𝓝 t)) :
    Tendsto (fun i => (T i).adjoint) f (𝓝 t.adjoint) :=
  ((adjoint (𝕜 := ℂ) (E := U) (F := V)).continuous.tendsto t).comp hT

private abbrev graphNormedSpace (S : Finset Index) : NormedSpace ℂ (lowGraph 0 S) :=
  (Submodule.innerProductSpace (lowGraph 0 S)).toNormedSpace

private abbrev exteriorNormedSpace (S : Finset Index) : NormedSpace ℂ (exteriorGraph 0 S) :=
  (Submodule.innerProductSpace (exteriorGraph 0 S)).toNormedSpace

private def rawApprox (S : Finset Index) (T : EuclideanSpace ℂ S →L[ℂ] exteriorGraph 0 S)
    (F : Finset Index) : EuclideanSpace ℂ S →L[ℂ] exteriorGraph 0 S :=
  (rightFourierTrial (T.comp (lowMassCoordinates S).toContinuousLinearMap) F).comp
    (lowMassChart S).toContinuousLinearMap

set_option maxHeartbeats 2400000 in
private theorem tendsto_rawApprox (S : Finset Index) (T : EuclideanSpace ℂ S →L[ℂ] exteriorGraph 0 S) :
    Tendsto (rawApprox S T) atTop (𝓝 T) := by
  let Q := T.comp (lowMassCoordinates S).toContinuousLinearMap
  have h := @tendsto_comp_maps _ (EuclideanSpace ℂ S) (lowGraph 0 S) (exteriorGraph 0 S)
    _ _ _ (graphNormedSpace S) _ (exteriorNormedSpace S) atTop (rightFourierTrial Q)
    (fun _ => (lowMassChart S).toContinuousLinearMap) Q (lowMassChart S).toContinuousLinearMap
    (tendsto_rightFourierTrial Q) tendsto_const_nhds
  have hQ : Q.comp (lowMassChart S).toContinuousLinearMap = T := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [Q, comp_apply, ContinuousLinearEquiv.coe_coe, lowMassChart,
      ContinuousLinearEquiv.apply_symm_apply]
  rw [hQ] at h
  exact h

private theorem rawApprox_supported (S : Finset Index) (T : EuclideanSpace ℂ S →L[ℂ] exteriorGraph 0 S)
    (F : Finset Index) (v : EuclideanSpace ℂ S) : ExteriorFourierSupported (F \ S) (rawApprox S T F v) := by
  classical
  intro n h
  by_cases hn : n ∈ S
  · exact (mem_exteriorGraph 0 S _).mp (rawApprox S T F v).property n hn
  · exact rightFourierTrial_supported (T.comp (lowMassCoordinates S).toContinuousLinearMap) F
      (lowMassChart S v) n (fun hF => h (Finset.mem_sdiff.mpr ⟨hF, hn⟩))

set_option maxHeartbeats 2400000 in
private theorem tendsto_weightedRightTrial_rawApprox (S : Finset Index) (W : ComparableFourierWeight)
    (R : EuclideanSpace ℂ S →L[ℂ] exteriorGraph 0 S) :
    Tendsto (fun F => weightedRightTrialOfRaw W S (rawApprox S ((W.exteriorChart S).toContinuousLinearMap.comp R) F))
      atTop (𝓝 R) := by
  let J := W.exteriorChart S
  have h := @tendsto_comp_maps _ (EuclideanSpace ℂ S) (exteriorGraph 0 S) (exteriorGraph 0 S)
    _ _ _ (exteriorNormedSpace S) _ (exteriorNormedSpace S) atTop
    (fun _ => J.symm.toContinuousLinearMap) (rawApprox S (J.toContinuousLinearMap.comp R))
    J.symm.toContinuousLinearMap (J.toContinuousLinearMap.comp R)
    tendsto_const_nhds (tendsto_rawApprox S _)
  have hJ : J.symm.toContinuousLinearMap.comp (J.toContinuousLinearMap.comp R) = R := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
  rw [hJ] at h
  exact h

set_option maxHeartbeats 3600000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- For the normalized exterior compression, omission gives finite physical
columns that pass the two-sided mass-weighted test with inverse bound one. -/
theorem exists_finite_raw_massWeighted_passingTrial_of_not_complexPresent (A : Field)
    (hA : BoundedField A) (E : ℝ) (z : Fin 3 → ℂ) (S : Finset Index) (W : ComparableFourierWeight)
    (D : exteriorGraph 0 S ≃L[ℂ] exteriorGraph 0 S)
    (hD : D.toContinuousLinearMap = weightedExteriorCompression W A hA E z S)
    (hO : ¬ ComplexPresent A hA E z) :
    ∃ (F : Finset Index) (R L : EuclideanSpace ℂ S →L[ℂ] exteriorGraph 0 S) (m : ℝ),
      Disjoint F S ∧ (∀ v, ExteriorFourierSupported F (R v)) ∧
      (∀ v, ExteriorFourierSupported F (L v)) ∧ 0 < m ∧
      MassWeightedPasses A hA E z S W (weightedRightTrialOfRaw W S R)
        (weightedLeftTrialOfRaw W S L) m := by
  let X := EuclideanSpace ℂ S
  let Y := exteriorGraph 0 S
  let J := W.exteriorChart S
  let Al := massWeightedLowBlock A hA E z S
  let Bl := massWeightedUpperBlock A hA E z S W
  let Cl := massWeightedLowerBlock A hA E z S W
  let r := D.symm.toContinuousLinearMap.comp Cl
  let l := Bl.comp D.symm.toContinuousLinearMap
  let la := adjoint (𝕜 := ℂ) (E := Y) (F := X) l
  let rawR := rawApprox S (J.toContinuousLinearMap.comp r)
  let rawL := rawApprox S (J.toContinuousLinearMap.comp la)
  let XR := fun F => weightedRightTrialOfRaw W S (rawR F)
  let XL := fun F => weightedLeftTrialOfRaw W S (rawL F)
  have hu := @Schur.isUnit_effective_of_block_injective X Y _ _ _ (exteriorNormedSpace S) _
    Al Bl Cl D (massWeightedBlock_injective_of_not_complexPresent A hA E z S W D hD hO)
  have hR : Tendsto XR atTop (𝓝 r) := tendsto_weightedRightTrial_rawApprox S W r
  have hL : Tendsto XL atTop (𝓝 l) := by
    have h := @tendsto_adjoint_maps _ X Y _ _ _ _ _ _ _ _ _
      (tendsto_weightedRightTrial_rawApprox S W la)
    simpa only [XL, rawL, la, J, weightedLeftTrialOfRaw, adjoint_adjoint] using h
  obtain ⟨m, hm, hfinal⟩ := @Schur.eventually_passes_with_inverse_bound_of_tendsto _ _ _ _
    _ (exteriorNormedSpace S) _ _ Al Bl Cl D XR XL hR hL hu 1
  obtain ⟨F, hF⟩ := hfinal.exists
  refine ⟨F \ S, rawR F, rawL F, m, Finset.sdiff_disjoint, rawApprox_supported S _ F,
    rawApprox_supported S _ F, hm, ?_⟩
  unfold Schur.trialEffective Schur.leftResidual Schur.rightResidual at hF
  rw [hD, mul_one] at hF
  unfold MassWeightedPasses
  exact hF

end PeriodicAcoustic.ComplexResidual
