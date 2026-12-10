import PeriodicAcoustic.Class62LowPlacementAction
import PeriodicAcoustic.Class62SignedCrossingSplit

/-! The low-strip placements form a finite symmetric matrix on the full
lattice. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class62

def allLowPlacements (g : DetuningGrid) : List LowDirectedPlacement :=
  (List.finRange 4).flatMap fun n =>
    (insideVerticalLayers g.strip).toList.flatMap (lowCrossingPlacements g (highLaurentTop n))

def lowPlacementEntry (L : List LowDirectedPlacement) (p q : DetuningRow) : ℕ :=
  (L.map fun t => if t.1 = p ∧ t.2.1 = q then t.2.2 else 0).sum

def roundedLowEntry (g : DetuningGrid) (p q : DetuningRow) : ℝ :=
  (lowPlacementEntry (allLowPlacements g) p q : ℝ)/100000000

theorem roundedLowEntry_nonneg (g : DetuningGrid) (p q : DetuningRow) :
    0 ≤ roundedLowEntry g p q := by unfold roundedLowEntry; positivity

theorem listSum_flatMap_low {I A M : Type*} [AddMonoid M] (L : List I)
    (F : I → List A) (f : A → M) :
    ((L.flatMap F).map f).sum = (L.map (fun a => ((F a).map f).sum)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
      simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]

theorem roundedLowEntry_symm (g : DetuningGrid) (p q : DetuningRow) :
    roundedLowEntry g p q = roundedLowEntry g q p := by
  apply congrArg (fun m : ℕ => (m : ℝ)/100000000)
  unfold lowPlacementEntry allLowPlacements
  simp_rw [listSum_flatMap_low,lowCrossingPlacementCoefficient_symm]

private theorem lowPlacementEntry_eq_zero {L : List LowDirectedPlacement} {p q : DetuningRow}
    (h : ∀ t ∈ L, (t.1,t.2.1) ≠ (p,q)) : lowPlacementEntry L p q = 0 := by
  unfold lowPlacementEntry
  apply List.sum_eq_zero
  intro m hm
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
  exact ite_eq_right (fun he => h t ht (Prod.ext he.1 he.2))

theorem lowPlacementEntry_pair_finite (L : List LowDirectedPlacement) :
    Function.HasFiniteSupport (fun pq : DetuningRow × DetuningRow => lowPlacementEntry L pq.1 pq.2) := by
  classical
  let S := (L.map (fun t => (t.1,t.2.1))).toFinset
  apply S.finite_toSet.subset
  intro pq hpq
  by_contra h
  apply hpq
  apply lowPlacementEntry_eq_zero
  intro t ht he
  exact h (List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,ht,he⟩))

theorem roundedLowEntry_pair_finite (g : DetuningGrid) :
    Function.HasFiniteSupport (fun pq : DetuningRow × DetuningRow => roundedLowEntry g pq.1 pq.2) := by
  apply (lowPlacementEntry_pair_finite (allLowPlacements g)).subset
  intro pq h hz
  apply h
  simp [roundedLowEntry,hz]

theorem roundedLowEntry_row_finite (g : DetuningGrid) (p : DetuningRow) :
    Function.HasFiniteSupport (roundedLowEntry g p) := by
  apply ((roundedLowEntry_pair_finite g).image Prod.snd).subset
  intro q hq
  exact ⟨(p,q),hq,rfl⟩

private theorem weightedLowList_tsum {I : Type*} [DecidableEq I]
    (L : List LowDirectedPlacement) (key : LowDirectedPlacement → I) (z : I → ℝ) :
    (∑' k : I, ((L.map fun t => if key t = k then (t.2.2 : ℝ)/100000000 else 0).sum)*z k) =
      (L.map fun t => ((t.2.2 : ℝ)/100000000)*z (key t)).sum := by
  have hFin (T : List LowDirectedPlacement) :
      Function.HasFiniteSupport (fun k : I =>
        ((T.map fun t => if key t = k then (t.2.2 : ℝ)/100000000 else 0).sum)*z k) := by
    apply ((T.map key).toFinset.finite_toSet).subset
    intro k hk
    by_contra h
    apply hk
    have hz : (T.map fun t => if key t = k then (t.2.2 : ℝ)/100000000 else 0).sum = 0 := by
      apply List.sum_eq_zero
      intro v hv
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
      exact ite_eq_right (fun he => h (List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,ht,he⟩)))
    dsimp only
    rw [hz,zero_mul]
  induction L with
  | nil => simp
  | cons a L ih =>
      simp only [List.map_cons,List.sum_cons,add_mul]
      have hA : Summable (fun k => (if key a = k then (a.2.2 : ℝ)/100000000 else 0)*z k) := by
        simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using
          summable_of_hasFiniteSupport (hFin [a])
      rw [hA.tsum_add (summable_of_hasFiniteSupport (hFin L)),ih]
      congr 1
      rw [tsum_eq_single (key a)]
      · simp
      · intro k hk
        simp [Ne.symm hk]

private theorem lowEntry_cast_eq (L : List LowDirectedPlacement) (p q : DetuningRow) :
    (lowPlacementEntry L p q : ℝ)/100000000 =
      (L.map fun t => if (t.1,t.2.1) = (p,q) then (t.2.2 : ℝ)/100000000 else 0).sum := by
  unfold lowPlacementEntry
  induction L with
  | nil => simp
  | cons a L ih =>
      simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_div,ih,Prod.mk.injEq]
      congr 1
      split <;> simp_all

theorem roundedLowEntry_pair_eq_placements (g : DetuningGrid) (z : DetuningRow → ℝ) :
    (∑' pq : DetuningRow × DetuningRow, roundedLowEntry g pq.1 pq.2*z pq.1*z pq.2) =
      ((allLowPlacements g).map fun t => ((t.2.2 : ℝ)/100000000)*z t.1*z t.2.1).sum := by
  unfold roundedLowEntry
  simp_rw [lowEntry_cast_eq,mul_assoc]
  exact weightedLowList_tsum (allLowPlacements g) (fun t => (t.1,t.2.1)) (fun pq => z pq.1*z pq.2)

end PeriodicAcoustic.Class62

