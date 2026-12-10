import PeriodicAcoustic.Class46ClosedGeometry
import PeriodicAcoustic.Class46WeakStarResolventAE

/-! Measurable axial limits in the fixed closed-slope geometry. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class46

open Class37 Class39 Class42 Class43

attribute [local instance] circleHaarMeasureSpace

/-- An essentially bounded measurable axial profile gives a bounded
field in the same fixed physical geometry. -/
theorem closedSlopeField_bounded_of_boundedPotential
    (α : Cell → ℝ) (hα : BoundedPotential α)
    (G : TransverseCell → Matrix (Fin 2) (Fin 2) ℝ)
    (hG : ∀ i j, Continuous (fun y => G y i j))
    (c : TransversePhase) (ψ : Cell → ℝ) (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection)) :
    BoundedField (closedSlopeField α G c ψ) := by
  let A := closedSlopeField (fun _ => 0) G c ψ
  have hA : BoundedField A :=
    continuous_boundedField (closedSlopeField_continuous _ continuous_const G hG c ψ hψ)
  have heq (i j : Fin 3) :
      (fun x : Cell => closedSlopeField α G c ψ x i j) =
        fun x => A x i j + (if i=0 ∧ j=0 then α x else 0) := by
    funext x
    simpa only [sub_zero] using closedSlopeField_axialReplacement α (fun _ => 0) G c ψ x i j
  refine ⟨fun i j => ?_,?_⟩
  · rw [heq]
    split_ifs
    · exact (hA.measurable i j).add hα.measurable
    · exact (hA.measurable i j).add aestronglyMeasurable_const
  · obtain ⟨K,hK⟩ := hα.bound
    obtain ⟨B,hB⟩ := hA.bound
    refine ⟨B+max K 0,fun i j => ?_⟩
    filter_upwards [hB i j,hK] with x hAx hαx
    rw [congrFun (heq i j) x]
    apply (abs_add_le _ _).trans (add_le_add hAx ?_)
    split_ifs
    · exact hαx.trans (le_max_left _ _)
    · simp only [abs_zero,le_max_right]

/-- Pointwise magnitude bounds on an almost-everywhere measurable axial
profile suffice for the same bounded-field conclusion. -/
theorem closedSlopeField_bounded_of_aemeasurable
    (α : Cell → ℝ) (hα : AEStronglyMeasurable α (volume : Measure Cell))
    (G : TransverseCell → Matrix (Fin 2) (Fin 2) ℝ)
    (hG : ∀ i j, Continuous (fun y => G y i j))
    (c : TransversePhase) (ψ : Cell → ℝ) (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection))
    {B : ℝ} (_hB : 0 ≤ B) (hCap : ∀ x, |α x| ≤ B) :
    BoundedField (closedSlopeField α G c ψ) :=
  closedSlopeField_bounded_of_boundedPotential α ⟨hα,B,Eventually.of_forall hCap⟩ G hG c ψ hψ

/-- The a.e. axial translation bounds on the scalar profile are
precisely the entry bounds required by the physical resolvent. -/
theorem closedSlopeField_axialEntryAELipschitz
    (α : Cell → ℝ) (G : TransverseCell → Matrix (Fin 2) (Fin 2) ℝ)
    (c : TransversePhase) {ψ : Cell → ℝ} (hψ : TransverseFunction ψ)
    {L : ℝ} (hα : ∀ t : ℝ, ∀ᵐ x : Cell ∂volume,
      |α (x+coordinateShift 0 t)-α x| ≤ L*|t|) :
    AxialEntryAELipschitz (closedSlopeField α G c ψ) L := by
  let A := closedSlopeField (fun _ => 0) G c ψ
  have hZero : realCoordinateDeriv 0 (fun _ : Cell => (0:ℝ)) = 0 := funext (fun _ => deriv_const _ _)
  have hBudget : AxialDerivativesBounded 1 0 (fun _ : Cell => (0:ℝ)) := by
    intro j hj x
    have h : j = 0 ∨ j = 1 := by omega
    rcases h with rfl | rfl
    · simp
    · simp only [Function.iterate_one,hZero,Pi.zero_apply,abs_zero]
      exact le_rfl
  have hSmooth : SmoothPeriodicScalar (fun _ : Cell => ((0 : ℝ) : ℂ)) := contDiff_const
  have hBase : AxialEntryLipschitz A 0 :=
    closedSlopeField_axialEntryLipschitz_of_budget _ hSmooth G c hψ hBudget
  have hStatic (t : ℝ) (x : Cell) (i j : Fin 3) :
      A (x+coordinateShift 0 t) i j = A x i j := by
    by_cases hij : i=0 ∧ j=0
    · obtain ⟨rfl,rfl⟩ := hij
      have h := (hBase t x).1
      rw [zero_mul,abs_nonpos_iff] at h
      exact sub_eq_zero.mp h
    · exact (hBase t x).2 i j hij
  have hRep (i j : Fin 3) (x : Cell) :
      closedSlopeField α G c ψ x i j = A x i j + (if i=0 ∧ j=0 then α x else 0) := by
    simpa only [sub_zero] using closedSlopeField_axialReplacement α (fun _ => 0) G c ψ x i j
  intro t
  filter_upwards [hα t] with x h
  constructor
  · rw [hRep,hRep,hStatic]
    simpa only [and_self,ite_true,add_sub_add_left_eq_sub] using h
  · intro i j hij
    simp only [hRep,ite_eq_right hij,add_zero,hStatic]

end PeriodicAcoustic.Class46
