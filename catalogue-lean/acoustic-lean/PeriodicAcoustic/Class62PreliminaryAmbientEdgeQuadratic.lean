import PeriodicAcoustic.Class62PreliminaryAmbientRows
import PeriodicAcoustic.Class62HorizontalSecondCenterSum

/-! The unclipped separately rounded preliminary placements dominate
each physical second-centre crossing. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class62

open Class59 Class65
open private listSum_filterMap_low from PeriodicAcoustic.Class62LowOffsetRows

def preliminaryQuadraticTerm (z : DetuningRow → ℝ) (t : PreliminaryPlacement) : ℝ :=
  ((t.2.2 : ℝ)/100000000)*z t.1*z t.2.1

private theorem preliminaryRawForceData_sum {M : Type*} [AddCommMonoid M] (p : DetuningRow)
    (F : DetuningRow × ℕ → M) (hZero : ∀ q : DetuningRow, F (q,0) = 0) :
    ((preliminaryRawForceData p).map F).sum =
      ∑ k : ForceOffset, F (forceInput p k, forceInputGrid p k) := by
  unfold preliminaryRawForceData
  rw [listSum_flatMap_low, listSum_finRange_low, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [listSum_filterMap_low, listSum_finRange_low]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hv : forceInputGrid p (a,b) = 0
  · simp [hv,hZero]
  · simp [hv]

private theorem preliminaryList_sum_two {A : Type*} (L : List A) (f : A → ℝ) :
    (L.map fun a => 2*f a).sum = 2*(L.map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons,ih,mul_add]

private theorem preliminaryDirectedCrossing_quad (z : DetuningRow → ℝ) (n r : ℤ) :
    ((preliminaryDirectedCrossing n r).map (preliminaryQuadraticTerm z)).sum =
      2*((preliminaryProcedurePairsWith preliminaryGrid preliminaryRawForceData n r).map
        (preliminaryQuadraticTerm z)).sum := by
  unfold preliminaryDirectedCrossing
  rw [listSum_flatMap_low, ← preliminaryList_sum_two]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,preliminaryQuadraticTerm]
  ring

set_option maxHeartbeats 1200000 in
theorem preliminaryCrossing_physical_le {e θ : ℝ}
    (hθ : HorizontalSquaresAvoid e 368 12 θ)
    (u : formGraph 0) (hu : normalizedPencil e (zeroVerticalPhase θ) u = 0)
    (n r : ℤ) (hn : -1 ≤ n ∧ n ≤ 2) :
    let f := formGraphValue 0 u
    (-2 : ℝ)*(horizontalSecondCenterPairing f n r).re ≤
      ((preliminaryDirectedCrossing n r).map (preliminaryQuadraticTerm (horizontalRowNorm f))).sum := by
  dsimp only
  let f := formGraphValue 0 u
  let z := horizontalRowNorm f
  rw [preliminaryDirectedCrossing_quad, show (-2 : ℝ) = 2*(-1) by norm_num, mul_assoc, neg_one_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (neg_le_abs _).trans
  unfold preliminaryProcedurePairsWith
  dsimp only
  by_cases hLow : r.natAbs ≤ preliminaryGrid.strip ∧ (r-1).natAbs ≤ preliminaryGrid.strip
  · rw [ite_eq_left hLow,listSum_flatMap_low]
    let Q (a b : DetuningRow × ℕ) :=
      ((lowStripPlacement preliminaryGrid n r b.2 a.2 : ℝ)/100000000)*z b.1*z a.1
    have hQ (a b : DetuningRow × ℕ) :
        preliminaryQuadraticTerm z (a.1,b.1,lowStripPlacement preliminaryGrid n r a.2 b.2) =
          Q a b := by
      dsimp [Q,preliminaryQuadraticTerm]
      rw [lowStripPlacement_swap preliminaryGrid n r a.2 b.2]
      ring
    simp only [List.map_map, Function.comp_def]
    change _ ≤ ((preliminaryRawForceData (n,r)).map fun a =>
      ((preliminaryRawForceData (n-2,r-1)).map fun b =>
        preliminaryQuadraticTerm z (a.1,b.1,lowStripPlacement preliminaryGrid n r a.2 b.2)).sum).sum
    simp_rw [hQ]
    have hInner (a : DetuningRow × ℕ) :
        ((preliminaryRawForceData (n-2,r-1)).map (Q a)).sum =
          ∑ b : ForceOffset, Q a (forceInput (n-2,r-1) b, forceInputGrid (n-2,r-1) b) :=
      preliminaryRawForceData_sum (n-2,r-1) (Q a)
        (fun q => by simp [Q,lowStripPlacement_left_zero])
    simp_rw [hInner]
    rw [preliminaryRawForceData_sum _ _
      (fun q => by simp [Q,lowStripPlacement_right_zero])]
    exact abs_secondCenterLow_le_rounded_placements preliminaryGrid (by decide) hθ u hu
      n r hn hLow.1 hLow.2
  · rw [ite_eq_right hLow,List.map_append,List.sum_append,List.map_map,List.map_map]
    have hZero : exteriorPlacement n r 0 = 0 := by
      simp [exteriorPlacement,roundUpQuotient]
    rw [preliminaryRawForceData_sum _ _ (fun q => by simp [preliminaryQuadraticTerm,hZero]),
      preliminaryRawForceData_sum _ _ (fun q => by simp [preliminaryQuadraticTerm,hZero])]
    have h := abs_secondCenterExterior_le_rounded_placements u hu n r hn
    refine h.trans_eq ?_
    dsimp [preliminaryQuadraticTerm,Function.comp_def]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    ring

#print axioms preliminaryCrossing_physical_le

end PeriodicAcoustic.Class62
