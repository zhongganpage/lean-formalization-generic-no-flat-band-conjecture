import PeriodicAcoustic.Class54SparseFill
import Std.Data.HashSet.Lemmas

/-! Hash-set adjacency computes the same minimum-degree graph recurrence
as the exact finite-set specification. -/

namespace PeriodicAcoustic.SparseFill

structure HashRow (α : Type*) [BEq α] [Hashable α] where
  vertex : α
  neighbors : Std.HashSet α

variable {α : Type*} [BEq α] [Hashable α]

def leastDegreeHashRow (row : HashRow α) : List (HashRow α) → HashRow α
  | [] => row
  | first :: tail =>
    let best := leastDegreeHashRow first tail
    if row.neighbors.size ≤ best.neighbors.size then row else best

def fillHashRow (pivot row : HashRow α) : HashRow α :=
  if pivot.vertex ∈ row.neighbors then
    ⟨row.vertex, ((row.neighbors ∪ pivot.neighbors).erase pivot.vertex).erase row.vertex⟩
  else row

def eliminateHash (pivot : HashRow α) (rows : List (HashRow α)) : List (HashRow α) :=
  (rows.filter (fun r => r.vertex != pivot.vertex)).map (fillHashRow pivot)

def hashTrace : ℕ → List (HashRow α) → List (HashRow α)
  | 0, _ => []
  | _ + 1, [] => []
  | k + 1, row :: rows =>
    let pivot := leastDegreeHashRow row rows
    pivot :: hashTrace k (eliminateHash pivot (row :: rows))

def hashOrder (rows : List (HashRow α)) : List α :=
  (hashTrace rows.length rows).map HashRow.vertex

variable [DecidableEq α] [LawfulBEq α] [LawfulHashable α]

def HashRow.toRow (r : HashRow α) : Row α :=
  ⟨r.vertex, r.neighbors.toList.toFinset⟩

omit [LawfulHashable α] in
@[simp] theorem HashRow.mem_toRow_neighbors (r : HashRow α) (v : α) :
    v ∈ r.toRow.neighbors ↔ v ∈ r.neighbors := by
  simp only [HashRow.toRow, List.mem_toFinset, Std.HashSet.mem_toList]

@[simp] theorem HashRow.toRow_card (r : HashRow α) :
    r.toRow.neighbors.card = r.neighbors.size := by
  have h : r.neighbors.toList.Nodup :=
    (Std.HashSet.distinct_toList (m := r.neighbors)).imp fun he => beq_eq_false_iff_ne.mp he
  rw [HashRow.toRow, List.toFinset_card_of_nodup h, Std.HashSet.length_toList]

theorem leastDegreeHashRow_toRow (row : HashRow α) (rows : List (HashRow α)) :
    (leastDegreeHashRow row rows).toRow = leastDegreeRow row.toRow (rows.map HashRow.toRow) := by
  induction rows generalizing row with
  | nil => rfl
  | cons first tail ih =>
    simp only [leastDegreeHashRow, List.map_cons, leastDegreeRow, ← ih first, HashRow.toRow_card]
    split <;> rfl

theorem fillHashRow_toRow (pivot row : HashRow α) :
    (fillHashRow pivot row).toRow = fillRow pivot.toRow row.toRow := by
  by_cases h : pivot.vertex ∈ row.neighbors
  · have he : pivot.toRow.vertex ∈ row.toRow.neighbors := (row.mem_toRow_neighbors _).mpr h
    rw [fillHashRow, fillRow, ite_eq_left h, ite_eq_left he]
    apply congrArg (Row.mk row.vertex)
    ext v
    simp only [HashRow.toRow, List.mem_toFinset, Std.HashSet.mem_toList, Std.HashSet.mem_erase,
      beq_eq_false_iff_ne, Finset.mem_erase, Finset.mem_union, ne_comm (b := v)]
    simp only [Std.HashSet.mem_iff_contains, Std.HashSet.mem_union_iff]
  · have he : pivot.toRow.vertex ∉ row.toRow.neighbors := fun ht => h ((row.mem_toRow_neighbors _).mp ht)
    rw [fillHashRow, fillRow, ite_eq_right h, ite_eq_right he]

private theorem eliminateHash_toRow (pivot : HashRow α) (rows : List (HashRow α)) :
    (eliminateHash pivot rows).map HashRow.toRow = eliminate pivot.toRow (rows.map HashRow.toRow) := by
  simp only [eliminateHash, eliminate, List.map_map, List.filter_map, Function.comp_def,
    fillHashRow_toRow]
  apply congrArg (fun f : HashRow α → Bool =>
    (rows.filter f).map (fun x => fillRow pivot.toRow x.toRow))
  funext row
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne, HashRow.toRow]

theorem hashTrace_toRow (k : ℕ) (rows : List (HashRow α)) :
    (hashTrace k rows).map HashRow.toRow = trace k (rows.map HashRow.toRow) := by
  induction k generalizing rows with
  | zero => rfl
  | succ k ih =>
    cases rows with
    | nil => rfl
    | cons first rest =>
      simp only [hashTrace, List.map_cons, trace, leastDegreeHashRow_toRow, ih, eliminateHash_toRow]

theorem hashOrder_eq_order (rows : List (HashRow α)) :
    hashOrder rows = order (rows.map HashRow.toRow) := by
  have h := congrArg (List.map Row.vertex) (hashTrace_toRow rows.length rows)
  simpa only [hashOrder, order, List.map_map, List.length_map, Function.comp_def, HashRow.toRow] using h

end PeriodicAcoustic.SparseFill
