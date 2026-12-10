import PeriodicAcoustic.FiniteFourierNoFlat
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Pi

/-! Generic nullity for coefficient vectors whose symmetric mean entries
also vary. The admissible bad set is Borel in the joint coordinates and
its fixed-mean sections are Lebesgue null. -/

noncomputable section

open Set MeasureTheory UnitAddTorus
open scoped BigOperators Topology

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- A fixed oscillatory Fourier family with additional independent or
redundant real coordinates for the symmetric mean. -/
structure VariableMeanFourierFamily (ι κ : Type*) where
  oscillatory : FourierArrayFamily κ
  meanDirections : ι → Fin 3 → Fin 3 → ℝ
  meanDirectionsSymmetric : ∀ l i j, meanDirections l i j = meanDirections l j i

namespace VariableMeanFourierFamily

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

abbrev Coefficients (ι κ : Type*) := (ι → ℝ) × (κ → ℝ)

/-- The zero-frequency coefficient, including a possible fixed offset. -/
def mean (F : VariableMeanFourierFamily ι κ) (u : ι → ℝ) (i j : Fin 3) : ℝ :=
  F.oscillatory.background i j + ∑ l, u l * F.meanDirections l i j

omit [Fintype κ] in
theorem mean_symmetric (F : VariableMeanFourierFamily ι κ) (u : ι → ℝ) (i j : Fin 3) :
    F.mean u i j = F.mean u j i := by
  unfold mean
  rw [F.oscillatory.backgroundSymmetric i j]
  congr 1
  exact Finset.sum_congr rfl (fun l _ => by rw [F.meanDirectionsSymmetric l i j])

/-- Fix the mean coordinates and retain the oscillatory directions. -/
def fixedMean (F : VariableMeanFourierFamily ι κ) (u : ι → ℝ) : FourierArrayFamily κ :=
  { F.oscillatory with background := F.mean u, backgroundSymmetric := F.mean_symmetric u }

/-- The tensor defined by the joint mean and oscillatory coordinates. -/
def tensor (F : VariableMeanFourierFamily ι κ) (p : Coefficients ι κ) : TrigTensor :=
  (F.fixedMean p.1).tensor p.2

theorem tensor_meanMatrix (F : VariableMeanFourierFamily ι κ) (p : Coefficients ι κ) (i j : Fin 3) :
    (F.tensor p).meanMatrix i j = F.mean p.1 i j :=
  (F.fixedMean p.1).tensor_meanMatrix p.2 i j

def admissible (F : VariableMeanFourierFamily ι κ) : Set (Coefficients ι κ) :=
  {p | positiveField (F.tensor p).field}

private def combinedDirections (F : VariableMeanFourierFamily ι κ) : Sum ι κ → Field :=
  Sum.elim (fun l _ => F.meanDirections l) (fun l => (F.oscillatory.basisTensor l).field)

omit [Fintype ι] [Fintype κ] in
private theorem combinedDirections_continuous (F : VariableMeanFourierFamily ι κ) (l : Sum ι κ)
    (i j : Fin 3) : Continuous (fun x => F.combinedDirections l x i j) := by
  cases l with
  | inl l => exact continuous_const
  | inr l => exact (F.oscillatory.basisTensor l).field_continuous i j

omit [Fintype ι] [Fintype κ] in
private theorem combinedDirections_bounded (F : VariableMeanFourierFamily ι κ) (l : Sum ι κ) :
    BoundedField (F.combinedDirections l) :=
  continuous_boundedField (F.combinedDirections_continuous l)

private theorem tensor_field_as_coefficientField (F : VariableMeanFourierFamily ι κ) (p : Coefficients ι κ) :
    (F.tensor p).field = coefficientField (fun _ => F.oscillatory.background) F.combinedDirections
      (Sum.elim p.1 p.2) := by
  rw [tensor,FourierArrayFamily.tensor_field]
  funext x i j
  simp only [coefficientField,coefficientDirection,combinedDirections,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    fixedMean,mean,FourierArrayFamily.basisTensor]
  ring

omit [Fintype ι] [Fintype κ] in
private theorem coefficientCombining_continuous :
    Continuous (fun p : Coefficients ι κ => (Sum.elim p.1 p.2 : Sum ι κ → ℝ)) := by
  apply continuous_pi
  intro l
  cases l with
  | inl l => exact (continuous_apply l).comp continuous_fst
  | inr l => exact (continuous_apply l).comp continuous_snd

theorem admissible_open (F : VariableMeanFourierFamily ι κ) : IsOpen F.admissible := by
  have h : F.admissible = (fun p : Coefficients ι κ => Sum.elim p.1 p.2) ⁻¹'
      admissibleCoefficientSet (fun _ => F.oscillatory.background) F.combinedDirections := by
    ext p
    change positiveField (F.tensor p).field ↔ ∃ a > 0, RealElliptic
      (coefficientField (fun _ => F.oscillatory.background) F.combinedDirections (Sum.elim p.1 p.2)) a
    rw [← tensor_field_as_coefficientField]
    exact positiveField_iff_uniform (F.tensor p).field_continuous
  rw [h]
  exact (admissibleCoefficientSet_isOpen _ _ F.combinedDirections_continuous).preimage coefficientCombining_continuous

omit [Fintype ι] [Fintype κ] in
private theorem fieldEntryCLM_eq_of_field_eq {A B : Field} (h : A = B)
    (hA : BoundedField A) (hB : BoundedField B) (i j : Fin 3) :
    fieldEntryCLM A hA i j = fieldEntryCLM B hB i j := by
  subst B
  rfl

theorem continuous_entry (F : VariableMeanFourierFamily ι κ) (i j : Fin 3) :
    Continuous (fun p => fieldEntryCLM (F.tensor p).field (F.tensor p).boundedField i j) := by
  let A₀ : Field := fun _ => F.oscillatory.background
  let hA₀ : BoundedField A₀ := continuous_boundedField fun _ _ => continuous_const
  have hEq (p : Coefficients ι κ) :
      fieldEntryCLM (F.tensor p).field (F.tensor p).boundedField i j =
        fieldEntryCLM (coefficientField A₀ F.combinedDirections (Sum.elim p.1 p.2))
          (coefficientField_bounded A₀ F.combinedDirections hA₀ F.combinedDirections_bounded (Sum.elim p.1 p.2)) i j :=
    fieldEntryCLM_eq_of_field_eq (F.tensor_field_as_coefficientField p) _ _ i j
  simp only [hEq]
  exact (continuous_coefficientField_entry A₀ F.combinedDirections hA₀ F.combinedDirections_bounded i j).comp
    coefficientCombining_continuous

/-- Admissibility enforces positive definiteness of the actual mean. -/
theorem mean_posDef_of_admissible (F : VariableMeanFourierFamily ι κ)
    {p : Coefficients ι κ} (hp : p ∈ F.admissible) (w : Phase) (hw : w ≠ 0) :
    0 < ∑ i, ∑ j, F.mean p.1 i j * (w i*w j) := by
  obtain ⟨a,ha,hEll⟩ := (positiveField_iff_uniform (F.tensor p).field_continuous).mp hp
  have hMean := (F.tensor p).meanMatrix_elliptic hEll 0 w
  obtain ⟨j,hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hsq : 0 < ∑ i, w i^2 := (sq_pos_of_ne_zero hj).trans_le
    (Finset.single_le_sum (fun i _ => sq_nonneg (w i)) (Finset.mem_univ j))
  simpa only [F.tensor_meanMatrix] using (mul_pos ha hsq).trans_le hMean

def bad (F : VariableMeanFourierFamily ι κ) : Set (Coefficients ι κ) :=
  {p ∈ F.admissible | ¬ NoFlatOn (F.tensor p).field univ}

theorem isGδ_good_in_admissible (F : VariableMeanFourierFamily ι κ) :
    IsGδ {p : F.admissible | NoFlatOn (F.tensor p.val).field univ} :=
  isGδ_noFlatOn_univ (fun p : F.admissible => (F.tensor p.val).field) (fun p => (F.tensor p.val).boundedField)
    (fun i j => (F.continuous_entry i j).comp continuous_subtype_val)
    (fun p => (positiveField_iff_uniform (F.tensor p.val).field_continuous).mp p.property)

theorem measurableSet_bad (F : VariableMeanFourierFamily ι κ) : MeasurableSet F.bad := by
  let G : Set F.admissible := {p | NoFlatOn (F.tensor p.val).field univ}
  have hEq : F.bad = (Subtype.val : F.admissible → Coefficients ι κ) '' Gᶜ := by
    ext p
    constructor
    · rintro ⟨hp,hbad⟩
      exact ⟨⟨p,hp⟩,hbad,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨p.property,hp⟩
  rw [hEq]
  exact (MeasurableEmbedding.subtype_coe F.admissible_open.measurableSet).measurableSet_image.mpr
    F.isGδ_good_in_admissible.measurableSet.compl

/-- The joint bad set is Lebesgue null, including the variable mean
coordinates. The fixed-mean bad sections are null on positive definite
means, and empty elsewhere. -/
theorem volume_bad_eq_zero (F : VariableMeanFourierFamily ι κ) : volume F.bad = 0 := by
  rw [Measure.volume_eq_prod]
  apply (Measure.measure_prod_null F.measurableSet_bad).mpr
  refine Filter.Eventually.of_forall (fun u => ?_)
  let G := F.fixedMean u
  change volume {v ∈ G.admissible | ¬ NoFlatOn (G.tensor v).field univ} = 0
  by_cases hm : ∀ (w : Phase), w ≠ 0 → 0 < ∑ i, ∑ j, F.mean u i j * (w i*w j)
  · exact (G.generic_noFlat hm).2.1
  · have hEmpty : {v ∈ G.admissible | ¬ NoFlatOn (G.tensor v).field univ} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro v hv
      exact hm (F.mean_posDef_of_admissible (p := (u,v)) hv.1)
    rw [hEmpty,measure_empty]

/-- The same Lebesgue nullity in a single coordinate vector, with any
enumeration of the joint finite index set. -/
theorem volume_bad_on_enumerated_coordinates (F : VariableMeanFourierFamily ι κ)
    {n : ℕ} (e : Fin n ≃ Sum ι κ) :
    volume {v : Fin n → ℝ | (fun l => v (e.symm (.inl l)),fun l => v (e.symm (.inr l))) ∈ F.bad} = 0 := by
  let e₁ := MeasurableEquiv.piCongrLeft (fun _ : Sum ι κ => ℝ) e
  let e₂ := MeasurableEquiv.sumPiEquivProdPi (fun _ : Sum ι κ => ℝ)
  have he₁ : MeasurePreserving e₁ volume volume := volume_measurePreserving_piCongrLeft (fun _ => ℝ) e
  have he₂ : MeasurePreserving e₂ volume volume := volume_measurePreserving_sumPiEquivProdPi (fun _ => ℝ)
  have hmap := he₂.comp he₁
  have h : volume ((e₂ ∘ e₁) ⁻¹' F.bad) = 0 :=
    (hmap.measure_preimage F.measurableSet_bad.nullMeasurableSet).trans F.volume_bad_eq_zero
  have h₁ (v : Fin n → ℝ) (l : Sum ι κ) : e₁ v l = v (e.symm l) := by
    change Equiv.piCongrLeft (fun _ : Sum ι κ => ℝ) e v l = _
    rw [Equiv.piCongrLeft_apply_eq_cast]
    rfl
  have hSet : {v : Fin n → ℝ | (fun l => v (e.symm (.inl l)),fun l => v (e.symm (.inr l))) ∈ F.bad} =
      (e₂ ∘ e₁) ⁻¹' F.bad := by
    ext v
    change _ ∈ F.bad ↔ (fun l => e₁ v (.inl l),fun l => e₁ v (.inr l)) ∈ F.bad
    simp only [h₁]
  rwa [hSet]

/-- Lebesgue nullity with the two coordinate types joined by a sum. -/
theorem volume_bad_on_sum_coordinates (F : VariableMeanFourierFamily ι κ) :
    volume {v : Sum ι κ → ℝ | (fun l => v (.inl l),fun l => v (.inr l)) ∈ F.bad} = 0 := by
  have h := (volume_measurePreserving_sumPiEquivProdPi (fun _ : Sum ι κ => ℝ)).measure_preimage
    F.measurableSet_bad.nullMeasurableSet
  exact h.trans F.volume_bad_eq_zero

end VariableMeanFourierFamily

end PeriodicAcoustic
