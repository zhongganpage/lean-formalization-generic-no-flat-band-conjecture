import PeriodicAcoustic.Class65MiddleLiteralExterior
import PeriodicAcoustic.Class65MiddleAnnulusSignDimension

/-! The positive-signed coordinate space has half the exterior dimension
and carries the uniform positive exterior gap. -/

noncomputable section

open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class65.MiddleWindowRow

open PeriodicAcoustic.Class63 PeriodicAcoustic.Class59

abbrev PositiveExteriorIndex (r : MiddleWindowRow) (T : Finset TransverseIndex) :=
  {i : LiftRow × T // r.liftRowSignature i.2.val i.1 = 1}

def positiveExteriorInsert (r : MiddleWindowRow) (T : Finset TransverseIndex) :
    EuclideanSpace ℂ (r.PositiveExteriorIndex T) →ₗ[ℂ] ExteriorSpace T where
  toFun x := WithLp.toLp 2 fun i =>
    if h : r.liftRowSignature i.2.val i.1 = 1 then x ⟨i,h⟩ else 0
  map_add' x y := by
    ext i
    change (if h : r.liftRowSignature i.2.val i.1 = 1 then (x+y) ⟨i,h⟩ else 0) =
      (if h : r.liftRowSignature i.2.val i.1 = 1 then x ⟨i,h⟩ else 0) +
        if h : r.liftRowSignature i.2.val i.1 = 1 then y ⟨i,h⟩ else 0
    split <;> simp_all [PiLp.add_apply]
  map_smul' c x := by
    ext i
    change (if h : r.liftRowSignature i.2.val i.1 = 1 then (c • x) ⟨i,h⟩ else 0) =
      c * (if h : r.liftRowSignature i.2.val i.1 = 1 then x ⟨i,h⟩ else 0)
    split <;> simp_all [PiLp.smul_apply]

theorem positiveExteriorInsert_apply (r : MiddleWindowRow) (T : Finset TransverseIndex)
    (x : EuclideanSpace ℂ (r.PositiveExteriorIndex T)) (i : LiftRow × T) :
    r.positiveExteriorInsert T x i =
      if h : r.liftRowSignature i.2.val i.1 = 1 then x ⟨i,h⟩ else 0 :=
  rfl

theorem positiveExteriorInsert_injective (r : MiddleWindowRow) (T : Finset TransverseIndex) :
    Function.Injective (r.positiveExteriorInsert T) := by
  intro x y h
  apply PiLp.ext
  intro i
  have hi := congrArg (fun z : ExteriorSpace T => z i.val) h
  simpa [positiveExteriorInsert_apply,i.prop] using hi

theorem positiveExteriorInsert_range_finrank (r : MiddleWindowRow) (T : Finset TransverseIndex) :
    Module.finrank ℂ (r.positiveExteriorInsert T).range = 4*T.card := by
  rw [LinearMap.finrank_range_of_inj (r.positiveExteriorInsert_injective T),
    finrank_euclideanSpace]
  exact r.positiveAnnulusRows_card T

theorem exteriorSignatureIsometry_positiveExteriorInsert (r : MiddleWindowRow)
    (T : Finset TransverseIndex) (x : EuclideanSpace ℂ (r.PositiveExteriorIndex T)) :
    r.exteriorSignatureIsometry T (r.positiveExteriorInsert T x) =
      r.positiveExteriorInsert T x := by
  apply PiLp.ext
  intro i
  rw [r.exteriorSignatureIsometry_apply,r.positiveExteriorInsert_apply]
  split
  · rename_i hi
    simp [exteriorSign,hi]
  · exact mul_zero _

set_option maxRecDepth 4096 in
theorem literalExterior_positiveExteriorInsert (r : MiddleWindowRow)
    (hr : r ∈ middleWindowRows) (hInertia : r.isAnalytic = false) (e : ℝ)
    (T : Finset TransverseIndex) (hDisj : Disjoint r.literalMiddleAnnulusCore T)
    (he : e ∈ r.energies) (x : EuclideanSpace ℂ (r.PositiveExteriorIndex T)) :
    let v := r.positiveExteriorInsert T x
    (r.pad : ℝ)*‖v‖^2 ≤ (inner ℂ v (r.exteriorOperator e T v)).re := by
  intro v
  let F := r.literalMiddleAnnulusCore
  let hWeight := r.exteriorWeight_pos_of_disjoint_literalCore hr hInertia T hDisj
  have hCoercive := r.exteriorOperator_weighted_coercive e F T hDisj he hWeight v
  have hFix : r.exteriorSignatureIsometry T v = v :=
    r.exteriorSignatureIsometry_positiveExteriorInsert T x
  rw [hFix,r.exteriorWeightSqrtEquiv_norm_sq] at hCoercive
  refine le_trans ?_ hCoercive
  rw [PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hm : i.2.val ∉ F := fun h => Finset.disjoint_left.mp hDisj h i.2.prop
  have h := r.pad_lt_exteriorWeight_of_outside_literal_core hr hInertia i.2.val i.1 hm
  have hw : (r.pad : ℝ) ≤ (r.exteriorWeight F i.2.val i.1 : ℝ) := by exact_mod_cast h.le
  exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)

end PeriodicAcoustic.Class65.MiddleWindowRow
