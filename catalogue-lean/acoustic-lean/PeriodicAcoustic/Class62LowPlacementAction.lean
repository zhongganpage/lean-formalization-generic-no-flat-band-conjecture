import PeriodicAcoustic.Class62RowLocalLowArithmetic

/-! Exact symmetry and integer row action of the two separately rounded
placements contributed by one low-strip pair. -/

namespace PeriodicAcoustic.Class62

abbrev LowDirectedPlacement := DetuningRow × DetuningRow × ℕ

def lowCrossingPlacements (g : DetuningGrid) (n r : ℤ) : List LowDirectedPlacement :=
  if r.natAbs ≤ g.strip ∧ (r-1).natAbs ≤ g.strip then
    let U := localForceData g (n,r)
    let V := localForceData g (n-2,r-1)
    U.flatMap fun a => V.flatMap fun b =>
      let w := lowStripPlacement g n r a.2 b.2
      [(a.1,b.1,w),(b.1,a.1,w)]
  else []

def lowReadPlacement (g : DetuningGrid) (x : Array ℕ) (p : DetuningRow) (a : LowDirectedPlacement) : ℕ :=
  if a.1 = p then a.2.2 * x.getD (g.index a.2.1) 0 else 0

private theorem list_sum_flatMap_nat {I A : Type*} (L : List I) (g : I → List A) (f : A → ℕ) :
    ((L.flatMap g).map f).sum = (L.map fun i => ((g i).map f).sum).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

private theorem list_sum_flatMap_nat' {I : Type*} (L : List I) (g : I → List ℕ) :
    (L.flatMap g).sum = (L.map fun i => (g i).sum).sum := by
  simpa only [List.map_id_fun,id_eq] using list_sum_flatMap_nat L g id

private theorem list_sum_map_add_nat {I : Type*} (L : List I) (f g : I → ℕ) :
    (L.map fun i => f i+g i).sum = (L.map f).sum+(L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      omega

private theorem list_sum_bimap_comm_nat {I A : Type*} (U : List I) (V : List A)
    (w : I → A → ℕ) :
    (U.map fun a => (V.map fun b => w a b).sum).sum =
      (V.map fun b => (U.map fun a => w a b).sum).sum := by
  induction U with
  | nil => simp
  | cons a U ih =>
      simp only [List.map_cons, List.sum_cons, ih, list_sum_map_add_nat]

private theorem list_sum_filter_guard_nat {I : Type*} (L : List I) (P : I → Prop) [DecidablePred P]
    (f : I → ℕ) :
    (L.map fun a => if P a then f a else 0).sum = ((L.filter (fun a => decide (P a))).map f).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
      by_cases h : P a <;> simp [h, ih]

private theorem list_sum_map_guard_nat {I : Type*} (L : List I) (p : Prop) [Decidable p]
    (f : I → ℕ) :
    (L.map fun a => if p then f a else 0).sum = if p then (L.map f).sum else 0 := by
  by_cases h : p <;> simp [h]

set_option maxHeartbeats 1000000 in
theorem lowCrossingPlacements_read_eq_localLowCrossingResponse (g : DetuningGrid)
    (x : Array ℕ) (p : DetuningRow) (n r : ℤ) :
    ((lowCrossingPlacements g n r).map (lowReadPlacement g x p)).sum =
      localLowCrossingResponse g x p n r := by
  unfold lowCrossingPlacements localLowCrossingResponse
  by_cases h : r.natAbs ≤ g.strip ∧ (r-1).natAbs ≤ g.strip
  · rw [ite_eq_left h, ite_eq_left h]
    set U := localForceData g (n,r)
    set V := localForceData g (n-2,r-1)
    simp only [list_sum_flatMap_nat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, lowReadPlacement, list_sum_map_add_nat, list_sum_flatMap_nat']
    apply congrArg₂ Nat.add
    · simp_rw [list_sum_map_guard_nat, list_sum_filter_guard_nat]
    · rw [list_sum_bimap_comm_nat]
      simp_rw [list_sum_map_guard_nat, list_sum_filter_guard_nat]
  · simp [h]

/-- Swapping the output and input row does not change a low edge’s
total rounded matrix entry. -/
theorem lowCrossingPlacementCoefficient_symm (g : DetuningGrid) (n r : ℤ) (p q : DetuningRow) :
    ((lowCrossingPlacements g n r).map
      (fun a => if a.1 = p ∧ a.2.1 = q then a.2.2 else 0)).sum =
    ((lowCrossingPlacements g n r).map
      (fun a => if a.1 = q ∧ a.2.1 = p then a.2.2 else 0)).sum := by
  unfold lowCrossingPlacements
  by_cases h : r.natAbs ≤ g.strip ∧ (r-1).natAbs ≤ g.strip
  · rw [ite_eq_left h]
    simp only [list_sum_flatMap_nat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    congr 1
    apply List.map_congr_left
    intro a _
    congr 1
    apply List.map_congr_left
    intro b _
    simp only [@and_comm (a.1 = q) (b.1 = p), @and_comm (b.1 = q) (a.1 = p)]
    exact add_comm _ _
  · simp [h]

end PeriodicAcoustic.Class62

