import PeriodicAcoustic.MassWeightedFiniteTrials
import PeriodicAcoustic.WeightedComplexSchurInterval

/-! The mass-normalized physical Schur operators are affine in the real energy. -/

noncomputable section

open ContinuousLinearMap UnitAddTorus

namespace PeriodicAcoustic.ComplexResidual

attribute [local instance] circleHaarMeasureSpace

private theorem sandwich_affine {X Y U V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (P : ℝ → U →L[ℂ] V) (L : V →L[ℂ] Y) (R : X →L[ℂ] U)
    (hP : ∀ e, P e = P 0 + (e : ℂ) • (P 1 - P 0)) (e : ℝ) :
    L.comp ((P e).comp R) = L.comp ((P 0).comp R) +
      (e : ℂ) • (L.comp ((P 1).comp R) - L.comp ((P 0).comp R)) := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [hP e, comp_apply, add_apply, smul_apply, sub_apply, map_add, map_smul, map_sub]

private theorem adjoint_affine {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (P : ℝ → U →L[ℂ] V) (hP : ∀ e, P e = P 0 + (e : ℂ) • (P 1 - P 0)) (e : ℝ) :
    (P e).adjoint = (P 0).adjoint + (e : ℂ) • ((P 1).adjoint - (P 0).adjoint) := by
  rw [hP e, map_add, map_smulₛₗ, map_sub]
  simp only [Complex.conj_ofReal]

/-- Affinity in energy is preserved when the energy unit changes. -/
theorem affine_energy_scale {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f : ℝ → V) (hf : ∀ e, f e = f 0 + (e : ℂ) • (f 1 - f 0)) (u t : ℝ) :
    f (u * t) = f 0 + (t : ℂ) • (f u - f 0) := by
  rw [hf (u * t), hf u, add_sub_cancel_left, smul_smul, Complex.ofReal_mul, mul_comm (u : ℂ)]

variable (A : Field) (hA : BoundedField A) (z : Fin 3 → ℂ) (S : Finset Index) (W : ComparableFourierWeight)
  (R L : EuclideanSpace ℂ S →L[ℂ] exteriorGraph 0 S)

set_option maxHeartbeats 1500000 in
theorem massWeightedRightResidualOfRaw_affine (e : ℝ) :
    massWeightedRightResidualOfRaw A hA e z S W R = massWeightedRightResidualOfRaw A hA 0 z S W R +
      (e : ℂ) • (massWeightedRightResidualOfRaw A hA 1 z S W R - massWeightedRightResidualOfRaw A hA 0 z S W R) := by
  simp only [massWeightedRightResidualOfRaw_eq]
  let J := (adjoint (𝕜 := ℂ) (E := exteriorGraph 0 S) (F := exteriorGraph 0 S) (W.exteriorChart S).toContinuousLinearMap).comp
    (exteriorGraph 0 S).orthogonalProjectionOnto
  let ne := (Submodule.innerProductSpace (exteriorGraph 0 S)).toNormedSpace
  let ng := (Submodule.innerProductSpace (formGraph 0)).toNormedSpace
  simp only [← comp_assoc]
  exact @sandwich_affine (EuclideanSpace ℂ S) (exteriorGraph 0 S) (formGraph 0) (formGraph 0)
    _ _ _ ne _ ng _ ng (fun e => complexFormPencil A hA e z) J (rawTrialDifference S R)
    (complexFormPencil_affine_energy A hA z) e

set_option maxHeartbeats 1600000 in
/-- The adjoint is affine in the real parameter. This uses that the
complex conjugate of a real energy is the same energy. -/
theorem massWeightedLeftResidualOfRaw_adjoint_affine (e : ℝ) :
    adjoint (𝕜 := ℂ) (E := exteriorGraph 0 S) (F := EuclideanSpace ℂ S) (massWeightedLeftResidualOfRaw A hA e z S W L) =
      adjoint (𝕜 := ℂ) (E := exteriorGraph 0 S) (F := EuclideanSpace ℂ S) (massWeightedLeftResidualOfRaw A hA 0 z S W L) +
      (e : ℂ) • (adjoint (𝕜 := ℂ) (E := exteriorGraph 0 S) (F := EuclideanSpace ℂ S)
        (massWeightedLeftResidualOfRaw A hA 1 z S W L) - adjoint (𝕜 := ℂ) (E := exteriorGraph 0 S) (F := EuclideanSpace ℂ S)
        (massWeightedLeftResidualOfRaw A hA 0 z S W L)) := by
  simp only [massWeightedLeftResidualOfRaw_adjoint_eq, ← comp_assoc]
  let J := (adjoint (𝕜 := ℂ) (E := exteriorGraph 0 S) (F := exteriorGraph 0 S) (W.exteriorChart S).toContinuousLinearMap).comp
    (exteriorGraph 0 S).orthogonalProjectionOnto
  let P e := complexFormPencil A hA e z
  let ng : InnerProductSpace ℂ (formGraph 0) := Submodule.innerProductSpace _
  let ne := (Submodule.innerProductSpace (exteriorGraph 0 S)).toNormedSpace
  have hp (e : ℝ) := @adjoint_affine (formGraph 0) (formGraph 0) _ ng _ _ ng _ P
    (complexFormPencil_affine_energy A hA z) e
  exact @sandwich_affine (EuclideanSpace ℂ S) (exteriorGraph 0 S) (formGraph 0) (formGraph 0)
    _ _ _ ne _ ng.toNormedSpace _ ng.toNormedSpace (fun e => (P e).adjoint) J (rawTrialDifference S L) hp e

set_option maxHeartbeats 1500000 in
theorem massWeightedTrialEffectiveOfRaw_affine (e : ℝ) :
    massWeightedTrialEffectiveOfRaw A hA e z S W R L = massWeightedTrialEffectiveOfRaw A hA 0 z S W R L +
      (e : ℂ) • (massWeightedTrialEffectiveOfRaw A hA 1 z S W R L - massWeightedTrialEffectiveOfRaw A hA 0 z S W R L) := by
  simp only [massWeightedTrialEffectiveOfRaw_eq]
  exact sandwich_affine (fun e => complexFormPencil A hA e z) (rawTrialDifference S L).adjoint
    (rawTrialDifference S R) (complexFormPencil_affine_energy A hA z) e

end PeriodicAcoustic.ComplexResidual
