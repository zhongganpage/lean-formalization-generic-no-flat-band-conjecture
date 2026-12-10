import PeriodicAcoustic.MassWeightedRawAffine
import PeriodicAcoustic.EtaRationalSchur
import PeriodicAcoustic.CompactWindowStability

/-! With one exterior chart and fixed raw trial maps, the physical residuals
and effective pencil for the literal unmatched tensor are jointly affine in
amplitude and normalized energy. -/

noncomputable section

open MeasureTheory UnitAddTorus ContinuousLinearMap
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Inertia.R159

attribute [local instance] circleHaarMeasureSpace

private def etaDifferenceField : Field := fun x i j => etaField 1 x i j - etaField 0 x i j

private theorem etaDifferenceField_bounded : BoundedField etaDifferenceField := by
  obtain ⟨b, hb⟩ := (etaField_bounded 1).bound
  obtain ⟨d, hd⟩ := (etaField_bounded 0).bound
  refine ⟨fun i j => ((etaField_bounded 1).measurable i j).sub ((etaField_bounded 0).measurable i j),
    ⟨b+d, fun i j => ?_⟩⟩
  filter_upwards [hb i j, hd i j] with x hx hy
  exact (abs_sub _ _).trans (add_le_add hx hy)

private theorem etaField_eq_affineDifference (η : ℝ) : etaField η = affineField (etaField 0) etaDifferenceField η := by
  funext x i j
  by_cases h : i = j
  · subst j
    by_cases h₀ : i = 0 <;> by_cases h₁ : i = 1 <;>
      simp [affineField, etaField, etaDifferenceField, h₀, h₁]
    ring
  · simp [affineField, etaField, etaDifferenceField, h]

private theorem eq_fieldEntryCLM_of_field_eq {A B : Field} (h : A = B) (hA : BoundedField A) (hB : BoundedField B)
    (i j : Fin 3) : fieldEntryCLM A hA i j = fieldEntryCLM B hB i j := by
  subst B
  rfl

private theorem fieldEntryCLM_eta (η : ℝ) (i j : Fin 3) :
    fieldEntryCLM (etaField η) (etaField_bounded η) i j =
      fieldEntryCLM (etaField 0) (etaField_bounded 0) i j +
      (η : ℂ) • fieldEntryCLM etaDifferenceField etaDifferenceField_bounded i j := by
  exact (eq_fieldEntryCLM_of_field_eq (etaField_eq_affineDifference η) _
    (affineField_bounded _ _ (etaField_bounded 0) etaDifferenceField_bounded η) i j).trans
    (fieldEntryCLM_affine _ _ (etaField_bounded 0) etaDifferenceField_bounded η i j)

set_option maxHeartbeats 1500000 in
/-- The slope in the amplitude is the complex kinetic pencil of the
fixed transverse modulation. The slope in normalized energy is the
negative mass form times `fourierEnergyUnit`. -/
theorem etaComplexPencil_affine (z : Fin 3 → ℂ) (η e : ℝ) :
    complexFormPencil (etaField η) (etaField_bounded η) (fourierEnergyUnit * e) z =
      complexFormPencil (etaField 0) (etaField_bounded 0) 0 z +
      (η : ℂ) • complexFormPencil etaDifferenceField etaDifferenceField_bounded 0 z +
      (e : ℂ) • (-((fourierEnergyUnit : ℂ) • (formGraphValue 0).adjoint.comp (formGraphValue 0))) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  have hG (c : ℂ) (w : formGraph 0) : inner ℂ v (c • w) = c * inner ℂ v w := inner_smul_right v w c
  have hV (x y : CellL2) (c : ℂ) : inner ℂ x (c • y) = c * inner ℂ x y := inner_smul_right x y c
  simp only [add_apply, smul_apply, neg_apply, inner_add_right, inner_neg_right, hG,
    inner_complexFormPencil, fieldEntryCLM_eta η, hV, Finset.sum_add_distrib, Finset.mul_sum,
    comp_apply, adjoint_inner_right, Complex.ofReal_mul, Complex.ofReal_zero, zero_mul, sub_zero]
  ring

/-- A family with fixed linear slopes in the amplitude and normalized energy. -/
def SchurParameterAffine {V : Type*} [AddCommGroup V] [Module ℂ V] (f : ℝ × ℝ → V) : Prop :=
  ∃ c u v : V, ∀ p, f p = c + (p.1 : ℂ) • u + (p.2 : ℂ) • v

namespace SchurParameterAffine

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {f : ℝ × ℝ → V}

/-- The three coefficients of a jointly affine map are its value at the
origin and the increments along the two unit coordinate directions. -/
theorem eq_value_add_unit_slopes (hf : SchurParameterAffine f) (p : ℝ × ℝ) :
    f p = f (0,0) + (p.1 : ℂ) • (f (1,0) - f (0,0)) + (p.2 : ℂ) • (f (0,1) - f (0,0)) := by
  obtain ⟨c,u,v,h⟩ := hf
  rw [h p, h (0,0), h (1,0), h (0,1)]
  simp

theorem sub_const (hf : SchurParameterAffine f) (c' : V) : SchurParameterAffine (fun p => f p - c') := by
  obtain ⟨c,u,v,h⟩ := hf
  refine ⟨c-c',u,v,fun p => ?_⟩
  change f p - c' = _
  rw [h]
  abel

end SchurParameterAffine

private theorem sandwich_parameterAffine {X Y U V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (P : ℝ × ℝ → U →L[ℂ] V) (L : V →L[ℂ] Y) (R : X →L[ℂ] U) (hP : SchurParameterAffine P) :
    SchurParameterAffine (fun p => L.comp ((P p).comp R)) := by
  obtain ⟨c,u,v,h⟩ := hP
  refine ⟨L.comp (c.comp R), L.comp (u.comp R), L.comp (v.comp R), fun p => ?_⟩
  apply ContinuousLinearMap.ext
  intro x
  simp only [h p, comp_apply, add_apply, smul_apply, map_add, map_smul]

private theorem adjoint_parameterAffine {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (P : ℝ × ℝ → U →L[ℂ] V) (hP : SchurParameterAffine P) :
    SchurParameterAffine (fun p => (P p).adjoint) := by
  obtain ⟨c,u,v,h⟩ := hP
  exact ⟨c.adjoint,u.adjoint,v.adjoint,fun p => by simp only [h p, map_add, map_smulₛₗ, Complex.conj_ofReal]⟩

private theorem etaComplexPencil_parameterAffine (z : Fin 3 → ℂ) : SchurParameterAffine
    (fun p => complexFormPencil (etaField p.1) (etaField_bounded p.1) (fourierEnergyUnit * p.2) z) := by
  exact ⟨_,_,_,fun p => etaComplexPencil_affine z p.1 p.2⟩

open ComplexResidual

variable (z : Fin 3 → ℂ) (S : Finset Index) (W : ComparableFourierWeight)
  (R L : EuclideanSpace ℂ S →L[ℂ] exteriorGraph 0 S)

def etaPhysicalRight (p : ℝ × ℝ) : EuclideanSpace ℂ S →L[ℂ] exteriorGraph 0 S :=
  massWeightedRightResidualOfRaw (etaField p.1) (etaField_bounded p.1) (fourierEnergyUnit * p.2) z S W R

def etaPhysicalLeft (p : ℝ × ℝ) : exteriorGraph 0 S →L[ℂ] EuclideanSpace ℂ S :=
  massWeightedLeftResidualOfRaw (etaField p.1) (etaField_bounded p.1) (fourierEnergyUnit * p.2) z S W L

def etaPhysicalEffective (p : ℝ × ℝ) : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S :=
  massWeightedTrialEffectiveOfRaw (etaField p.1) (etaField_bounded p.1) (fourierEnergyUnit * p.2) z S W R L

set_option maxHeartbeats 1600000 in
theorem etaPhysicalRight_affine : SchurParameterAffine (etaPhysicalRight z S W R) := by
  let J := (adjoint (𝕜 := ℂ) (E := exteriorGraph 0 S) (F := exteriorGraph 0 S) (W.exteriorChart S).toContinuousLinearMap).comp
    (exteriorGraph 0 S).orthogonalProjectionOnto
  let P := fun p : ℝ × ℝ => complexFormPencil (etaField p.1) (etaField_bounded p.1) (fourierEnergyUnit * p.2) z
  have he : etaPhysicalRight z S W R = fun p => J.comp ((P p).comp (rawTrialDifference S R)) := by
    funext p
    simp only [etaPhysicalRight, massWeightedRightResidualOfRaw_eq, J, P, comp_assoc]
  rw [he]
  let ne := (Submodule.innerProductSpace (exteriorGraph 0 S)).toNormedSpace
  let ng := (Submodule.innerProductSpace (formGraph 0)).toNormedSpace
  exact @sandwich_parameterAffine (EuclideanSpace ℂ S) (exteriorGraph 0 S) (formGraph 0) (formGraph 0)
    _ _ _ ne _ ng _ ng P J (rawTrialDifference S R) (etaComplexPencil_parameterAffine z)

set_option maxHeartbeats 1600000 in
theorem etaPhysicalLeftAdjoint_affine : SchurParameterAffine (fun p =>
    adjoint (𝕜 := ℂ) (E := exteriorGraph 0 S) (F := EuclideanSpace ℂ S) (etaPhysicalLeft z S W L p)) := by
  let J := (adjoint (𝕜 := ℂ) (E := exteriorGraph 0 S) (F := exteriorGraph 0 S) (W.exteriorChart S).toContinuousLinearMap).comp
    (exteriorGraph 0 S).orthogonalProjectionOnto
  let P := fun p : ℝ × ℝ => complexFormPencil (etaField p.1) (etaField_bounded p.1) (fourierEnergyUnit * p.2) z
  have he : (fun p => adjoint (𝕜 := ℂ) (E := exteriorGraph 0 S) (F := EuclideanSpace ℂ S)
      (etaPhysicalLeft z S W L p)) = fun p => J.comp ((P p).adjoint.comp (rawTrialDifference S L)) := by
    funext p
    simp only [etaPhysicalLeft, massWeightedLeftResidualOfRaw_adjoint_eq, J, P, comp_assoc]
  rw [he]
  let ng : InnerProductSpace ℂ (formGraph 0) := Submodule.innerProductSpace _
  let ne := (Submodule.innerProductSpace (exteriorGraph 0 S)).toNormedSpace
  have hp := @adjoint_parameterAffine (formGraph 0) (formGraph 0) _ ng _ _ ng _ P (etaComplexPencil_parameterAffine z)
  exact @sandwich_parameterAffine (EuclideanSpace ℂ S) (exteriorGraph 0 S) (formGraph 0) (formGraph 0)
    _ _ _ ne _ ng.toNormedSpace _ ng.toNormedSpace (fun p => (P p).adjoint) J (rawTrialDifference S L) hp

set_option maxHeartbeats 1400000 in
theorem etaPhysicalEffective_affine : SchurParameterAffine (etaPhysicalEffective z S W R L) := by
  have he : etaPhysicalEffective z S W R L = _ := funext fun p => massWeightedTrialEffectiveOfRaw_eq _ _ _ _ _ _ _ _
  rw [he]
  exact sandwich_parameterAffine _ (rawTrialDifference S L).adjoint (rawTrialDifference S R)
    (etaComplexPencil_parameterAffine z)

end PeriodicAcoustic.Inertia.R159
