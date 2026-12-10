import PeriodicAcoustic.Class56ReferenceRows
import PeriodicAcoustic.Class56RetainedPencil
import PeriodicAcoustic.Class56BoundaryArithmetic
import PeriodicAcoustic.Class56LiteralHarmonics
import PeriodicAcoustic.Class40IrrationalWeakCrossing

/-! The physical finite crossing between the four Class 56 reference
groups, including the three restored transverse means. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class56

open Class37 Class38 Class40 Class49

attribute [local instance] circleHaarMeasureSpace

def crossingReferenceRows : Finset ℤ := Finset.Icc (-3) 2

private theorem crossing_label_in_rows (r m : ℤ)
    (h : sourceReferenceGroup r ≠ sourceReferenceGroup m) (hlag : |r-m| ≤ 2) :
    r ∈ crossingReferenceRows := by
  obtain ⟨hl,hh⟩ := abs_le.mp hlag
  apply Finset.mem_Icc.mpr
  constructor
  · by_contra! hn
    have hr : r ≤ -2 := by omega
    have hm : m ≤ -2 := by omega
    exact h (by simp [sourceReferenceGroup,hr,hm])
  · by_contra! hn
    have hr : 1 ≤ r := by omega
    have hm : 1 ≤ m := by omega
    have hr0 : ¬ r ≤ -2 := by omega
    have hm0 : ¬ m ≤ -2 := by omega
    have hr1 : r ≠ -1 := by omega
    have hr2 : r ≠ 0 := by omega
    have hm1 : m ≠ -1 := by omega
    have hm2 : m ≠ 0 := by omega
    exact h (by simp [sourceReferenceGroup,hr0,hm0,hr1,hr2,hm1,hm2])

theorem crossing_labels_in_rows (r m : ℤ)
    (h : sourceReferenceGroup r ≠ sourceReferenceGroup m) (hlag : |r-m| ≤ 2) :
    r ∈ crossingReferenceRows ∧ m ∈ crossingReferenceRows := by
  refine ⟨crossing_label_in_rows r m h hlag,crossing_label_in_rows m r h.symm ?_⟩
  simpa only [abs_sub_comm] using hlag

theorem normalizedReferenceHop_zero_largeLag (r m : ℤ) (h : 2 < |r-m|) :
    normalizedReferenceHop r m = 0 := by
  have h0 : r-m ≠ 0 := by intro h'; simp [h'] at h
  have h1 : r-m ≠ 1 := by intro h'; simp [h'] at h
  have h2 : r-m ≠ 2 := by intro h'; simp [h'] at h
  have hm1 : r-m ≠ -1 := by intro h'; norm_num [h'] at h
  have hm2 : r-m ≠ -2 := by intro h'; norm_num [h'] at h
  apply ContinuousLinearMap.ext
  intro g
  apply ext_inner_left ℂ
  intro f
  rw [normalizedReferenceHop,smul_apply,inner_smul_right,finiteAxialHop_pair_eq_slice]
  simp only [axialSliceFourierCoeff_alpha_explicit,h0,h1,h2,hm1,hm2,ite_false,add_zero,zero_mul,
    integral_zero,mul_zero,zero_apply,inner_zero_right]

private theorem normalizedReferenceHop_inner_projected (r m a b : ℤ) (f g : CellL2) :
    inner ℂ (axialL2Projection r f) (normalizedReferenceHop a b (axialL2Projection m g)) =
      if a = r ∧ b = m then inner ℂ f (normalizedReferenceHop a b g) else 0 := by
  by_cases h₁ : a = r
  · subst a
    by_cases h₂ : b = m
    · subst b
      simp only [true_and,ite_true,normalizedReferenceHop,finiteAxialHop,smul_apply,
        inner_smul_right,ContinuousLinearMap.comp_apply]
      rw [axialL2Projection_idempotent,← axialL2Projection_inner,
        axialL2Projection_idempotent,axialL2Projection_inner]
    · simp only [h₂,and_false,ite_false,normalizedReferenceHop,finiteAxialHop,smul_apply,
        ContinuousLinearMap.comp_apply,axialL2Projection_orthogonal h₂,map_zero,smul_zero,inner_zero_right]
  · simp only [h₁,false_and,ite_false,normalizedReferenceHop,finiteAxialHop,smul_apply,
      inner_smul_right,ContinuousLinearMap.comp_apply]
    rw [← axialL2Projection_inner,axialL2Projection_orthogonal h₁,inner_zero_left,mul_zero,mul_zero]

/-- The actual cross-group couplings of the uncorrected reference. -/
def uncorrectedCrossing : CellL2 →L[ℂ] CellL2 :=
  ∑ r ∈ crossingReferenceRows, ∑ m ∈ crossingReferenceRows,
    if sourceReferenceGroup r ≠ sourceReferenceGroup m then normalizedReferenceHop r m else 0

private theorem uncorrectedCrossing_inner_rows (r m : ℤ) (f g : CellL2) :
    inner ℂ (axialL2Projection r f) (uncorrectedCrossing (axialL2Projection m g)) =
      if r ∈ crossingReferenceRows ∧ m ∈ crossingReferenceRows ∧
        sourceReferenceGroup r ≠ sourceReferenceGroup m then
        inner ℂ f (normalizedReferenceHop r m g) else 0 := by
  unfold uncorrectedCrossing
  simp only [sum_apply,inner_sum]
  have h (a b : ℤ) :
      inner ℂ (axialL2Projection r f)
          ((if sourceReferenceGroup a ≠ sourceReferenceGroup b then normalizedReferenceHop a b else 0)
            (axialL2Projection m g)) =
        if a = r then if b = m then
          if sourceReferenceGroup r ≠ sourceReferenceGroup m then
            inner ℂ f (normalizedReferenceHop r m g) else 0
        else 0 else 0 := by
    by_cases ha : a = r
    · subst a
      by_cases hb : b = m
      · subst b
        by_cases hc : sourceReferenceGroup r ≠ sourceReferenceGroup m <;>
          simp [hc,normalizedReferenceHop_inner_projected]
      · by_cases hc : sourceReferenceGroup r ≠ sourceReferenceGroup b <;>
          simp [hb,hc,normalizedReferenceHop_inner_projected]
    · by_cases hc : sourceReferenceGroup a ≠ sourceReferenceGroup b <;>
        simp [ha,hc,normalizedReferenceHop_inner_projected]
  simp_rw [h]
  let v := if sourceReferenceGroup r ≠ sourceReferenceGroup m then
    inner ℂ f (normalizedReferenceHop r m g) else 0
  change (∑ a ∈ crossingReferenceRows, ∑ b ∈ crossingReferenceRows,
    if a = r then if b = m then v else 0 else 0) = _
  have hInner (a : ℤ) :
      (∑ b ∈ crossingReferenceRows, if a = r then if b = m then v else 0 else 0) =
        if a = r ∧ m ∈ crossingReferenceRows then v else 0 := by
    by_cases ha : a = r
    · simp only [ha,ite_true,true_and,Finset.sum_ite_eq']
    · simp [ha]
  simp_rw [hInner]
  by_cases hm : m ∈ crossingReferenceRows
  · simp only [hm,and_true,Finset.sum_ite_eq']
    by_cases hr : r ∈ crossingReferenceRows <;> simp [hr,v]
  · simp [hm]

/-- Exact weak graph decomposition at the literal complex phase, before
restoring the first-harmonic means. -/
theorem normalizedPencil_eq_blocks_add_uncorrectedCrossing (e : ℝ) (β : Fin 2 → ℝ) :
    normalizedPencil e β = sourceReferenceCompression (normalizedPencil e β) +
      (formGraphValue 0).adjoint.comp (uncorrectedCrossing.comp (formGraphValue 0)) := by
  apply graphOperator_eq_of_axialRowPairings
  intro r m v u
  rw [add_apply,inner_add_right,sourceReferenceCompression_inner_rows]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,axialProjection_value]
  rw [uncorrectedCrossing_inner_rows]
  by_cases h : sourceReferenceGroup r = sourceReferenceGroup m
  · simp [h]
  · rw [ite_eq_right h,zero_add]
    have hrm : r ≠ m := fun hre => h (congrArg sourceReferenceGroup hre)
    rw [normalizedPencil_offDiagonal_rows e β hrm]
    by_cases hLag : |r-m| ≤ 2
    · obtain ⟨hr,hm⟩ := crossing_labels_in_rows r m h hLag
      simp [h,hr,hm]
    · rw [normalizedReferenceHop_zero_largeLag r m (lt_of_not_ge hLag)]
      simp

/-- The restored constant transverse coefficient on a single adjacent
axial link, in the normalized momentum convention. -/
def restoredMeanHop (r m : ℤ) : CellL2 →L[ℂ] CellL2 :=
  ((-3/40:ℂ)*shiftedAxialMomentum r*shiftedAxialMomentum m) •
    (characterL2Mul (g (r-m) 0 0)).comp (axialL2Projection m)

/-- The three adjacent links in both orientations. -/
def restoredMeanLinks : CellL2 →L[ℂ] CellL2 :=
  restoredMeanHop (-2) (-1)+restoredMeanHop (-1) (-2)+
    restoredMeanHop (-1) 0+restoredMeanHop 0 (-1)+restoredMeanHop 0 1+restoredMeanHop 1 0

def actualCrossing : CellL2 →L[ℂ] CellL2 := uncorrectedCrossing-restoredMeanLinks

theorem retainedPencil_eq_blocks_add_restoredLinks (e : ℝ) (β : Fin 2 → ℝ) :
    retainedPencil e β actualCrossing =
      sourceReferenceCompression (normalizedPencil e β) +
        (formGraphValue 0).adjoint.comp (restoredMeanLinks.comp (formGraphValue 0)) := by
  let V := formGraphValue 0
  let A := V.adjoint.comp (uncorrectedCrossing.comp V)
  let B := V.adjoint.comp (restoredMeanLinks.comp V)
  let T := normalizedPencil e β
  let R := sourceReferenceCompression T
  have h : T = R+A := normalizedPencil_eq_blocks_add_uncorrectedCrossing e β
  simp only [retainedPencil,actualCrossing,ContinuousLinearMap.sub_comp,ContinuousLinearMap.comp_sub]
  change T-(A-B) = R+B
  calc
    _ = (R+A)-(A-B) := congrArg (fun W : formGraph 0 →L[ℂ] formGraph 0 => W-(A-B)) h
    _ = _ := by abel

end PeriodicAcoustic.Class56
