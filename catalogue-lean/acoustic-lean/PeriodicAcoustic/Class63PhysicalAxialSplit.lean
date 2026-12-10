import PeriodicAcoustic.Class63WindowData
import PeriodicAcoustic.Class56ReferenceCrossing

/-! The literal weak pencil splits across the four retained axial rows
and the true exterior, with precisely the bounded boundary hops. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class63

open Class38 Class40 Class56

attribute [local instance] circleHaarMeasureSpace

def coreAxialRows : Finset ℤ := {-2,-1,0,1}
def tailBoundaryAxialRows : Finset ℤ := {-4,-3,2,3}

theorem mem_coreAxialRows (r : ℤ) : r ∈ coreAxialRows ↔ -2 ≤ r ∧ r ≤ 1 := by
  simp only [coreAxialRows,Finset.mem_insert,Finset.mem_singleton]
  omega

theorem mem_tailBoundaryAxialRows (r : ℤ) :
    r ∈ tailBoundaryAxialRows ↔ (-4 ≤ r ∧ r ≤ -3) ∨ (2 ≤ r ∧ r ≤ 3) := by
  simp only [tailBoundaryAxialRows,Finset.mem_insert,Finset.mem_singleton]
  omega

theorem core_to_exterior_labels {r m : ℤ} (hr : r ∈ coreAxialRows) (hm : m ∉ coreAxialRows)
    (hLag : |r-m| ≤ 2) : m ∈ tailBoundaryAxialRows := by
  rw [mem_coreAxialRows] at hr hm
  rw [mem_tailBoundaryAxialRows]
  have h := abs_le.mp hLag
  omega

def coreGraphProjection : formGraph 0 →L[ℂ] formGraph 0 :=
  ∑ r ∈ coreAxialRows, axialProjection r

def exteriorGraphProjection : formGraph 0 →L[ℂ] formGraph 0 :=
  1-coreGraphProjection

private theorem axialProjection_projected (r m : ℤ) (u : formGraph 0) :
    axialProjection r (axialProjection m u) = if r = m then axialProjection m u else 0 := by
  by_cases h : r = m
  · subst r
    rw [ite_eq_left rfl, axialProjection_idempotent]
  · rw [ite_eq_right h]
    apply formGraph_zero_of_value_zero 0
    rw [axialProjection_value, axialProjection_value, axialL2Projection_orthogonal h]

theorem coreGraphProjection_on_row (m : ℤ) (u : formGraph 0) :
    coreGraphProjection (axialProjection m u) =
      if m ∈ coreAxialRows then axialProjection m u else 0 := by
  simp only [coreGraphProjection,sum_apply,axialProjection_projected,Finset.sum_ite_eq']

theorem exteriorGraphProjection_on_row (m : ℤ) (u : formGraph 0) :
    exteriorGraphProjection (axialProjection m u) =
      if m ∈ coreAxialRows then 0 else axialProjection m u := by
  rw [exteriorGraphProjection,sub_apply,one_apply_eq_self,coreGraphProjection_on_row]
  split <;> simp

/-- The two ordered cross blocks in the actual physical L² values. -/
def axialBoundaryBank (F G : Finset ℤ) : CellL2 →L[ℂ] CellL2 :=
  ∑ r ∈ F, ∑ m ∈ G, normalizedReferenceHop r m

abbrev leftBoundaryBank := axialBoundaryBank coreAxialRows tailBoundaryAxialRows
abbrev rightBoundaryBank := axialBoundaryBank tailBoundaryAxialRows coreAxialRows

private theorem normalizedHop_inner_projected (r m a b : ℤ) (f g : CellL2) :
    inner ℂ (axialL2Projection r f) (normalizedReferenceHop a b (axialL2Projection m g)) =
      if a = r then if b = m then inner ℂ f (normalizedReferenceHop a b g) else 0 else 0 := by
  by_cases ha : a = r
  · subst a
    by_cases hb : b = m
    · subst b
      simp only [ite_true,normalizedReferenceHop,finiteAxialHop,smul_apply,
        inner_smul_right,ContinuousLinearMap.comp_apply]
      rw [axialL2Projection_idempotent,← axialL2Projection_inner,
        axialL2Projection_idempotent,axialL2Projection_inner]
    · simp only [hb,ite_true,ite_false,normalizedReferenceHop,finiteAxialHop,smul_apply,
        ContinuousLinearMap.comp_apply,axialL2Projection_orthogonal hb,map_zero,smul_zero,inner_zero_right]
  · simp only [ha,ite_false,normalizedReferenceHop,finiteAxialHop,smul_apply,
      inner_smul_right,ContinuousLinearMap.comp_apply]
    rw [← axialL2Projection_inner,axialL2Projection_orthogonal ha,inner_zero_left,mul_zero,mul_zero]

theorem axialBoundaryBank_inner_rows (F G : Finset ℤ) (r m : ℤ) (f g : CellL2) :
    inner ℂ (axialL2Projection r f) (axialBoundaryBank F G (axialL2Projection m g)) =
      if r ∈ F ∧ m ∈ G then inner ℂ f (normalizedReferenceHop r m g) else 0 := by
  unfold axialBoundaryBank
  simp only [sum_apply,inner_sum,normalizedHop_inner_projected]
  have hInner (a : ℤ) :
      (∑ b ∈ G, if a = r then if b = m then inner ℂ f (normalizedReferenceHop a b g) else 0 else 0) =
        if a = r ∧ m ∈ G then inner ℂ f (normalizedReferenceHop a m g) else 0 := by
    by_cases ha : a = r <;> simp [ha,Finset.sum_ite_eq']
  simp_rw [hInner]
  by_cases hm : m ∈ G <;> simp [hm,Finset.sum_ite_eq']

/-- The exact physical four-row/exterior split at the source phase. The
bank entries are bounded value-space hops, with no kinetic contribution
between the retained and exterior axial labels. -/
theorem normalizedPencil_eq_core_exterior_add_boundary (e : ℝ) (β : Fin 2 → ℝ) :
    let T := normalizedPencil e β
    let V := formGraphValue 0
    T = coreGraphProjection.adjoint.comp (T.comp coreGraphProjection) +
      exteriorGraphProjection.adjoint.comp (T.comp exteriorGraphProjection) +
        V.adjoint.comp ((leftBoundaryBank+rightBoundaryBank).comp V) := by
  dsimp only
  apply graphOperator_eq_of_axialRowPairings
  intro r m v u
  simp only [add_apply,inner_add_right,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,
    coreGraphProjection_on_row,exteriorGraphProjection_on_row,axialProjection_value,axialBoundaryBank_inner_rows]
  by_cases hr : r ∈ coreAxialRows <;> by_cases hm : m ∈ coreAxialRows
  · have rt : r ∉ tailBoundaryAxialRows := by
      rw [mem_coreAxialRows] at hr
      rw [mem_tailBoundaryAxialRows]
      omega
    have mt : m ∉ tailBoundaryAxialRows := by
      rw [mem_coreAxialRows] at hm
      rw [mem_tailBoundaryAxialRows]
      omega
    simp [hr,hm,rt,mt]
  · have hne : r ≠ m := fun h => hm (h ▸ hr)
    rw [normalizedPencil_offDiagonal_rows e β hne]
    by_cases hlag : |r-m| ≤ 2
    · have ht := core_to_exterior_labels hr hm hlag
      simp [hr,hm,ht]
    · rw [normalizedReferenceHop_zero_largeLag r m (lt_of_not_ge hlag)]
      simp [hr,hm]
  · have hne : r ≠ m := fun h => hr (h ▸ hm)
    rw [normalizedPencil_offDiagonal_rows e β hne]
    by_cases hlag : |r-m| ≤ 2
    · have ht := core_to_exterior_labels hm hr (by simpa only [abs_sub_comm] using hlag)
      simp [hr,hm,ht]
    · rw [normalizedReferenceHop_zero_largeLag r m (lt_of_not_ge hlag)]
      simp [hr,hm]
  · simp [hr,hm]

end PeriodicAcoustic.Class63
