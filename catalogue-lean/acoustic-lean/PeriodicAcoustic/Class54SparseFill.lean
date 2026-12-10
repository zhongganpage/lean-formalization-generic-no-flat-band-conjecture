import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange

/-! Exact symbolic fill and stable minimum-degree ordering for the finite
Hermitian comparisons of Classes 54 and 55. The vertex list is supplied
in the initial Class 52 order. -/

namespace PeriodicAcoustic.SparseFill

structure Row (α : Type*) where
  vertex : α
  neighbors : Finset α

variable {α : Type*}

/-- Choose the least current degree, retaining the first row in a tie. -/
def leastDegreeRow (row : Row α) : List (Row α) → Row α
  | [] => row
  | first :: rest =>
    let best := leastDegreeRow first rest
    if row.neighbors.card ≤ best.neighbors.card then row else best

private theorem leastDegreeRow_mem (row : Row α) (rows : List (Row α)) :
    leastDegreeRow row rows ∈ row :: rows := by
  induction rows generalizing row with
  | nil => simp [leastDegreeRow]
  | cons first rest ih =>
    rw [leastDegreeRow]
    split
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih first)

private theorem leastDegreeRow_card_le (row : Row α) (rows : List (Row α))
    (other : Row α) (ho : other ∈ row :: rows) :
    (leastDegreeRow row rows).neighbors.card ≤ other.neighbors.card := by
  induction rows generalizing row with
  | nil =>
    obtain rfl := List.mem_singleton.mp ho
    exact le_rfl
  | cons first rest ih =>
    rw [leastDegreeRow]
    rcases List.mem_cons.mp ho with rfl | hs
    · split
      · exact le_rfl
      · exact (Nat.lt_of_not_ge ‹_›).le
    · split
      · rename_i h
        exact Nat.le_trans h (ih first hs)
      · exact ih first hs

/-- The selected row has strictly smaller degree than every earlier row,
and degree at most that of every later row. -/
theorem leastDegreeRow_split (row : Row α) (rows : List (Row α)) :
    ∃ earlier later, row :: rows = earlier ++ leastDegreeRow row rows :: later ∧
      (∀ r ∈ earlier, (leastDegreeRow row rows).neighbors.card < r.neighbors.card) ∧
      (∀ r ∈ later, (leastDegreeRow row rows).neighbors.card ≤ r.neighbors.card) := by
  induction rows generalizing row with
  | nil => exact ⟨[], [], rfl, by simp, by simp⟩
  | cons first rest ih =>
    obtain ⟨earlier, later, hs, hpre, hpost⟩ := ih first
    by_cases h : row.neighbors.card ≤ (leastDegreeRow first rest).neighbors.card
    · refine ⟨[], first :: rest, by simp [leastDegreeRow, h], by simp, ?_⟩
      intro other ho
      rw [leastDegreeRow, ite_eq_left h]
      exact h.trans (leastDegreeRow_card_le first rest other ho)
    · refine ⟨row :: earlier, later, ?_, ?_, ?_⟩
      · rw [leastDegreeRow, ite_eq_right h]
        exact congrArg (List.cons row) hs
      · intro other ho
        rw [leastDegreeRow, ite_eq_right h]
        rcases List.mem_cons.mp ho with rfl | hmem
        · exact Nat.lt_of_not_ge h
        · exact hpre other hmem
      · simpa only [leastDegreeRow, ite_eq_right h] using hpost

variable [DecidableEq α]

/-- Preserve the old row when it has no edge to the pivot. Otherwise its
possible nonzeros also include the other neighbors of the pivot. -/
def fillRow (pivot row : Row α) : Row α :=
  if pivot.vertex ∈ row.neighbors then
    ⟨row.vertex, ((row.neighbors ∪ pivot.neighbors).erase pivot.vertex).erase row.vertex⟩
  else row

@[simp] theorem fillRow_vertex (pivot row : Row α) :
    (fillRow pivot row).vertex = row.vertex := by
  unfold fillRow
  split <;> rfl

theorem mem_fillRow_iff (pivot row : Row α) (v : α)
    (hloop : row.vertex ∉ row.neighbors) :
    v ∈ (fillRow pivot row).neighbors ↔
      v ≠ pivot.vertex ∧ v ≠ row.vertex ∧
      (v ∈ row.neighbors ∨ pivot.vertex ∈ row.neighbors ∧ v ∈ pivot.neighbors) := by
  by_cases hp : pivot.vertex ∈ row.neighbors
  · simp [fillRow, hp, and_left_comm]
  · simp only [fillRow, hp, ite_false, false_and, or_false]
    refine ⟨fun h => ⟨?_, ?_, h⟩, fun h => h.2.2⟩
    · exact fun he => hp (he ▸ h)
    · exact fun he => hloop (he ▸ h)

/-- Eliminate the chosen row while preserving the initial relative order
of the surviving vertices. -/
def eliminate (pivot : Row α) (rows : List (Row α)) : List (Row α) :=
  (rows.filter (fun r => r.vertex != pivot.vertex)).map (fillRow pivot)

theorem mem_eliminate_iff (pivot : Row α) (rows : List (Row α)) (r : Row α) :
    r ∈ eliminate pivot rows ↔
      ∃ source ∈ rows, source.vertex ≠ pivot.vertex ∧ fillRow pivot source = r := by
  simp [eliminate, and_assoc]

theorem eliminate_vertices (pivot : Row α) (rows : List (Row α)) :
    (eliminate pivot rows).map Row.vertex = (rows.map Row.vertex).filter (· != pivot.vertex) := by
  simp [eliminate, List.map_map, List.filter_map, Function.comp_def]

/-- Construct the rows from the exact off-diagonal nonzero pattern. -/
def ofAdjacency (vertices : List α) (edge : α → α → Bool) : List (Row α) :=
  vertices.map fun u => ⟨u, (vertices.filter fun v => u != v && edge u v).toFinset⟩

@[simp] theorem ofAdjacency_vertices (vertices : List α) (edge : α → α → Bool) :
    (ofAdjacency vertices edge).map Row.vertex = vertices := by
  simp [ofAdjacency, List.map_map, Function.comp_def]

/-- The relation represented by the current rows. -/
def Adjacent (rows : List (Row α)) (u v : α) : Prop :=
  ∃ r ∈ rows, r.vertex = u ∧ v ∈ r.neighbors

theorem adjacent_ofAdjacency_iff (vertices : List α) (edge : α → α → Bool)
    (u v : α) :
    Adjacent (ofAdjacency vertices edge) u v ↔
      u ∈ vertices ∧ v ∈ vertices ∧ u ≠ v ∧ edge u v = true := by
  simp [Adjacent, ofAdjacency]

theorem ofAdjacency_loopless (vertices : List α) (edge : α → α → Bool)
    (r : Row α) (hr : r ∈ ofAdjacency vertices edge) : r.vertex ∉ r.neighbors := by
  intro h
  have hloop := (adjacent_ofAdjacency_iff vertices edge r.vertex r.vertex).mp ⟨r, hr, rfl, h⟩
  exact hloop.2.2.1 rfl

/-- The exact symbolic possible-fill recurrence after one pivot. -/
def possibleFill (edge : α → α → Prop) (pivot u v : α) : Prop :=
  u ≠ pivot ∧ v ≠ pivot ∧ u ≠ v ∧ (edge u v ∨ edge u pivot ∧ edge pivot v)

omit [DecidableEq α] in
private theorem row_eq_of_vertex_eq (rows : List (Row α))
    (hkeys : (rows.map Row.vertex).Nodup) {r s : Row α}
    (hr : r ∈ rows) (hs : s ∈ rows) (he : r.vertex = s.vertex) : r = s := by
  induction rows with
  | nil => simp at hr
  | cons t rest ih =>
    rw [List.map_cons, List.nodup_cons] at hkeys
    rcases List.mem_cons.mp hr with hrEq | hrRest
    · subst r
      rcases List.mem_cons.mp hs with hsEq | hsRest
      · exact hsEq.symm
      · exact (hkeys.1 (List.mem_map.mpr ⟨s, hsRest, he.symm⟩)).elim
    · rcases List.mem_cons.mp hs with hsEq | hsRest
      · subst s
        exact (hkeys.1 (List.mem_map.mpr ⟨r, hrRest, he⟩)).elim
      · exact ih hkeys.2 hrRest hsRest

/-- The stored graph after elimination is exactly the possible-fill
graph, including edges that might cancel in the numerical update. -/
theorem adjacent_eliminate_iff (rows : List (Row α)) {pivot : Row α}
    (hkeys : (rows.map Row.vertex).Nodup) (hloop : ∀ r ∈ rows, r.vertex ∉ r.neighbors)
    (hp : pivot ∈ rows) (u v : α) :
    Adjacent (eliminate pivot rows) u v ↔ possibleFill (Adjacent rows) pivot.vertex u v := by
  constructor
  · rintro ⟨r, hr, rfl, hv⟩
    obtain ⟨source, hs, hsp, rfl⟩ := (mem_eliminate_iff pivot rows r).mp hr
    rw [fillRow_vertex]
    obtain ⟨hvp, hvs, hv | ⟨hps, hv⟩⟩ :=
      (mem_fillRow_iff pivot source v (hloop source hs)).mp hv
    · exact ⟨hsp, hvp, hvs.symm, Or.inl ⟨source, hs, rfl, hv⟩⟩
    · exact ⟨hsp, hvp, hvs.symm, Or.inr ⟨⟨source, hs, rfl, hps⟩, ⟨pivot, hp, rfl, hv⟩⟩⟩
  · rintro ⟨hup, hvp, huv, ⟨source, hs, rfl, hv⟩ | ⟨⟨source, hs, rfl, hps⟩, dest, hd, hdp, hv⟩⟩
    · refine ⟨fillRow pivot source, (mem_eliminate_iff pivot rows _).mpr ⟨source, hs, hup, rfl⟩,
        fillRow_vertex pivot source, ?_⟩
      exact (mem_fillRow_iff pivot source v (hloop source hs)).mpr ⟨hvp, huv.symm, Or.inl hv⟩
    · obtain rfl := row_eq_of_vertex_eq rows hkeys hd hp hdp
      refine ⟨fillRow dest source, (mem_eliminate_iff dest rows _).mpr ⟨source, hs, hup, rfl⟩,
        fillRow_vertex dest source, ?_⟩
      exact (mem_fillRow_iff dest source v (hloop source hs)).mpr ⟨hvp, huv.symm, Or.inr ⟨hps, hv⟩⟩

/-- Duplicate-free loopless rows stay duplicate-free and loopless. -/
theorem eliminate_preserves_shape (rows : List (Row α)) (pivot : Row α)
    (hkeys : (rows.map Row.vertex).Nodup) (hloop : ∀ r ∈ rows, r.vertex ∉ r.neighbors) :
    ((eliminate pivot rows).map Row.vertex).Nodup ∧
      ∀ r ∈ eliminate pivot rows, r.vertex ∉ r.neighbors := by
  refine ⟨by rw [eliminate_vertices]; exact hkeys.filter _, ?_⟩
  intro r hr
  obtain ⟨source, hs, _, rfl⟩ := (mem_eliminate_iff pivot rows r).mp hr
  rw [fillRow_vertex]
  exact fun h => ((mem_fillRow_iff pivot source _ (hloop source hs)).mp h).2.1 rfl

/-- Carry out the recurrence with one unit of fuel per pivot. The row
at each output step records the neighbors used for the clique fill. -/
def trace : ℕ → List (Row α) → List (Row α)
  | 0, _ => []
  | _ + 1, [] => []
  | k + 1, row :: rows =>
    let pivot := leastDegreeRow row rows
    pivot :: trace k (eliminate pivot (row :: rows))

/-- The actual vertex order, with initial positions supplying tie breaks. -/
def order (rows : List (Row α)) : List α :=
  (trace rows.length rows).map Row.vertex

private theorem trace_perm (k : ℕ) (rows : List (Row α)) (hk : rows.length ≤ k)
    (hkeys : (rows.map Row.vertex).Nodup) : List.Perm ((trace k rows).map Row.vertex) (rows.map Row.vertex) := by
  induction k generalizing rows with
  | zero =>
    have hr : rows = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hk)
    simp [hr, trace]
  | succ k ih =>
    cases rows with
    | nil => simp [trace]
    | cons row rest =>
      let pivot := leastDegreeRow row rest
      have hmem : pivot.vertex ∈ (row :: rest).map Row.vertex :=
        List.mem_map.mpr ⟨pivot, leastDegreeRow_mem row rest, rfl⟩
      have hErase : (eliminate pivot (row :: rest)).map Row.vertex =
          ((row :: rest).map Row.vertex).erase pivot.vertex := by
        rw [eliminate_vertices, hkeys.erase_eq_filter]
      have hLength : (eliminate pivot (row :: rest)).length ≤ k := by
        rw [← List.length_map (f := Row.vertex), hErase, List.length_erase_of_mem hmem,
          List.length_map]
        omega
      have hNodup : ((eliminate pivot (row :: rest)).map Row.vertex).Nodup := by
        rw [hErase]
        exact hkeys.erase _
      have hp := ih _ hLength hNodup
      rw [hErase] at hp
      change List.Perm (pivot.vertex :: (trace k (eliminate pivot (row :: rest))).map Row.vertex) _
      exact (hp.cons _).trans (List.perm_cons_erase hmem).symm

theorem order_perm (rows : List (Row α)) (hkeys : (rows.map Row.vertex).Nodup) :
    List.Perm (order rows) (rows.map Row.vertex) :=
  trace_perm rows.length rows le_rfl hkeys

/-- Running the algorithm on an exact pattern visits every supplied
vertex exactly once. -/
theorem order_ofAdjacency_perm (vertices : List α) (edge : α → α → Bool)
    (hkeys : vertices.Nodup) : List.Perm (order (ofAdjacency vertices edge)) vertices := by
  simpa only [ofAdjacency_vertices] using
    order_perm (ofAdjacency vertices edge) (by simpa only [ofAdjacency_vertices] using hkeys)

/-- The current rows after taking a prefix of the computed pivot order. -/
def remainingRows : ℕ → List (Row α) → List (Row α)
  | 0, rows => rows
  | _ + 1, [] => []
  | k + 1, row :: rows =>
    remainingRows k (eliminate (leastDegreeRow row rows) (row :: rows))

/-- Iterate the exact possible-fill rule along a list of pivot vertices. -/
def possibleFillClosure (edge : α → α → Prop) (pivots : List α) : α → α → Prop :=
  pivots.foldl possibleFill edge

/-- At every prefix, the stored sparse graph agrees with the symbolic
closure along the vertices selected by the algorithm. -/
theorem adjacent_remainingRows_iff (k : ℕ) (rows : List (Row α))
    (hkeys : (rows.map Row.vertex).Nodup) (hloop : ∀ r ∈ rows, r.vertex ∉ r.neighbors)
    (u v : α) :
    Adjacent (remainingRows k rows) u v ↔
      possibleFillClosure (Adjacent rows) ((trace k rows).map Row.vertex) u v := by
  induction k generalizing rows with
  | zero => rfl
  | succ k ih =>
    cases rows with
    | nil => rfl
    | cons row rest =>
      let pivot := leastDegreeRow row rest
      have hp : pivot ∈ row :: rest := leastDegreeRow_mem row rest
      obtain ⟨hkeys', hloop'⟩ := eliminate_preserves_shape (row :: rest) pivot hkeys hloop
      have hstep : Adjacent (eliminate pivot (row :: rest)) =
          possibleFill (Adjacent (row :: rest)) pivot.vertex :=
        funext fun i => funext fun j =>
          propext (adjacent_eliminate_iff (row :: rest) hkeys hloop hp i j)
      change Adjacent (remainingRows k (eliminate pivot (row :: rest))) u v ↔
        possibleFillClosure (possibleFill (Adjacent (row :: rest)) pivot.vertex)
          ((trace k (eliminate pivot (row :: rest))).map Row.vertex) u v
      rw [← hstep]
      exact ih _ hkeys' hloop'

/-- Specialize the algorithm to positions in the matrix's original order. -/
def finOrder (n : ℕ) (edge : Fin n → Fin n → Bool) : List (Fin n) :=
  order (ofAdjacency (List.finRange n) edge)

theorem finOrder_perm (n : ℕ) (edge : Fin n → Fin n → Bool) :
    List.Perm (finOrder n edge) (List.finRange n) :=
  order_ofAdjacency_perm _ edge (List.nodup_finRange n)

theorem finOrder_nodup (n : ℕ) (edge : Fin n → Fin n → Bool) :
    (finOrder n edge).Nodup :=
  (finOrder_perm n edge).nodup_iff.mpr (List.nodup_finRange n)

theorem finOrder_length (n : ℕ) (edge : Fin n → Fin n → Bool) :
    (finOrder n edge).length = n :=
  (finOrder_perm n edge).length_eq.trans List.length_finRange

/-- Reindex the matrix by the computed minimum-degree order. -/
noncomputable def finOrderEquiv (n : ℕ) (edge : Fin n → Fin n → Bool) : Fin n ≃ Fin n := by
  let f (i : Fin n) := (finOrder n edge).get (i.cast (finOrder_length n edge).symm)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro i j hij
    have h := (finOrder_nodup n edge).injective_get hij
    exact Fin.ext (congrArg (fun q : Fin (finOrder n edge).length => q.val) h)
  · intro j
    have hj : j ∈ finOrder n edge := (finOrder_perm n edge).mem_iff.mpr (List.mem_finRange j)
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hj
    exact ⟨i.cast (finOrder_length n edge), hi⟩

@[simp] theorem finOrderEquiv_apply (n : ℕ) (edge : Fin n → Fin n → Bool) (i : Fin n) :
    finOrderEquiv n edge i = (finOrder n edge).get (i.cast (finOrder_length n edge).symm) :=
  rfl

omit [DecidableEq α] in
/-- If the only data known about a matrix is its symbolic nonzero pattern,
a Schur update outside the possible-fill graph is identically zero. -/
theorem hermitianUpdate_eq_zero_of_not_possibleFill {R : Type*}
    [DivisionRing R] [StarAddMonoid R] {edge : α → α → Prop} (A : α → α → R)
    (hsym : ∀ {a b}, edge a b → edge b a)
    (hzero : ∀ i j, i ≠ j → ¬ edge i j → A i j = 0) {pivot u v : α}
    (hup : u ≠ pivot) (hvp : v ≠ pivot) (huv : u ≠ v)
    (hfill : ¬ possibleFill edge pivot u v) :
    A u v - (A u pivot / A pivot pivot) * star (A v pivot) = 0 := by
  have hdirect : ¬ edge u v := fun h => hfill ⟨hup, hvp, huv, Or.inl h⟩
  rw [hzero u v huv hdirect]
  by_cases hleft : edge u pivot
  · have hright : ¬ edge v pivot := fun h => hfill ⟨hup, hvp, huv, Or.inr ⟨hleft, hsym h⟩⟩
    rw [hzero v pivot hvp hright, star_zero, mul_zero, sub_zero]
  · rw [hzero u pivot hup hleft, zero_div, zero_mul, sub_zero]

end PeriodicAcoustic.SparseFill

