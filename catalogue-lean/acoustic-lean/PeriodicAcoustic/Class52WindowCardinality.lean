import PeriodicAcoustic.Class52WindowTable
import PeriodicAcoustic.Class52IndexGeometry
import Std.Data.TreeSet.Lemmas

/-! Reflected cardinalities for the exact Class 52 padded Fourier sets.
The evaluator uses balanced trees of integer triples. -/

namespace PeriodicAcoustic.Class52

open Class49

attribute [local instance] lexOrd

private abbrev LatticeLabel := ℤ × ℤ × ℤ
private abbrev LabelTree := Std.TreeSet LatticeLabel

private def labelEquiv : LatticeLabel ≃ Index where
  toFun p := g p.1 p.2.1 p.2.2
  invFun n := (n 0, n 1, n 2)
  left_inv _ := rfl
  right_inv n := by
    funext i
    fin_cases i <;> rfl

private theorem labelEquiv_add (p q : LatticeLabel) :
    labelEquiv (p+q) = labelEquiv p+labelEquiv q := by
  funext i
  fin_cases i <;> rfl

private def integerInterval (a : ℤ) (length : ℕ) : List ℤ :=
  (List.range length).map fun j : ℕ => a + (j : ℤ)

private theorem mem_integerInterval (a x : ℤ) (length : ℕ) :
    x ∈ integerInterval a length ↔ a ≤ x ∧ x < a + (length : ℤ) := by
  rw [integerInterval, List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hj' := List.mem_range.mp hj
    omega
  · rintro ⟨hl, hu⟩
    exact ⟨(x-a).toNat, List.mem_range.mpr (by omega), by omega⟩

private def seedGrid : List LatticeLabel :=
  (integerInterval (-13) 27).flatMap fun a =>
    (integerInterval (-2) 4).flatMap fun x =>
      (integerInterval (-2) 4).map fun y => (a,x,y)

private theorem mem_seedGrid (p : LatticeLabel) :
    p ∈ seedGrid ↔
      -13 ≤ p.1 ∧ p.1 ≤ 13 ∧ -2 ≤ p.2.1 ∧ p.2.1 ≤ 1 ∧ -2 ≤ p.2.2 ∧ p.2.2 ≤ 1 := by
  rcases p with ⟨a,x,y⟩
  simp only [seedGrid, List.mem_flatMap, List.mem_map, Prod.mk.injEq, mem_integerInterval]
  constructor
  · rintro ⟨a', ha, x', hx, y', hy, rfl, rfl, rfl⟩
    omega
  · rintro ⟨ha₁,ha₂,hx₁,hx₂,hy₁,hy₂⟩
    exact ⟨a, by omega, x, by omega, y, by omega, rfl, rfl, rfl⟩

private theorem seed_coordinate_bounds {r : WindowRow} {n : Index}
    (hn : n ∈ class52Seed r.gamma1 r.gamma2 r.upper) :
    -13 ≤ n 0 ∧ n 0 ≤ 13 ∧ -2 ≤ n 1 ∧ n 1 ≤ 1 ∧ -2 ≤ n 2 ∧ n 2 ≤ 1 := by
  obtain ⟨h0, h1, h2⟩ := class52Seed_coordinate_bounds r.gamma1 r.gamma2 r.upper hn
  exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2⟩

private def diagonal100 (r : WindowRow) (p : LatticeLabel) : ℤ :=
  8*p.1^2+25*(4*p.2.1+(r.gamma1Twice : ℤ))^2+25*(4*p.2.2+(r.gamma2Twice : ℤ))^2

private theorem diagonal100_cast (r : WindowRow) (p : LatticeLabel) :
    (diagonal100 r p : ℚ) = 100*rationalStencilDiagonal r.gamma1 r.gamma2 (labelEquiv p) := by
  change _ = 100*((2/25)*(p.1 : ℚ)^2+(2*(p.2.1 : ℚ)+r.gamma1)^2+
    (2*(p.2.2 : ℚ)+r.gamma2)^2)
  unfold diagonal100 WindowRow.gamma1 WindowRow.gamma2
  push_cast
  ring

private theorem diagonal100_le_iff (r : WindowRow) (p : LatticeLabel) :
    diagonal100 r p ≤ (r.upperCent : ℤ) ↔
      rationalStencilDiagonal r.gamma1 r.gamma2 (labelEquiv p) ≤ r.upper := by
  rw [← Int.cast_le (R := ℚ), diagonal100_cast]
  change 100*_ ≤ (r.upperCent : ℚ) ↔ _ ≤ (r.upperCent : ℚ)/100
  exact ((le_div_iff₀ (by norm_num : (0 : ℚ) < 100)).trans
    (by rw [mul_comm])).symm

private def differenceList : List LatticeLabel :=
  [(-2,0,-1),(-1,-2,-1),(-1,-2,0),(-1,-1,-1),(-1,-1,0),(-1,0,-1),(-1,0,0),
    (0,-1,-1),(0,-1,0),(0,0,0),(0,1,0),(0,1,1),(1,0,0),(1,0,1),
    (1,1,0),(1,1,1),(1,2,0),(1,2,1),(2,0,1)]

private theorem differenceList_eq :
    (differenceList.map labelEquiv).toFinset = class52StencilDifferences := by
  decide +kernel

private theorem mem_differenceList_iff (p : LatticeLabel) :
    p ∈ differenceList ↔ labelEquiv p ∈ class52StencilDifferences := by
  rw [← differenceList_eq, List.mem_toFinset, List.mem_map]
  constructor
  · exact fun hp => ⟨p,hp,rfl⟩
  · rintro ⟨q,hq,h⟩
    exact labelEquiv.injective h ▸ hq

private def seedTree (r : WindowRow) : LabelTree :=
  Std.TreeSet.ofList (seedGrid.filter fun p => decide (p.1 ≠ 0 ∧ diagonal100 r p ≤ (r.upperCent : ℤ))) compare

private def padTree (T : LabelTree) : LabelTree :=
  Std.TreeSet.ofList
    ((T.toList.flatMap fun a => differenceList.map fun b => a+b).filter fun p => decide (p.1 ≠ 0)) compare

private def rowTree (r : WindowRow) : ℕ → LabelTree
  | 0 => seedTree r
  | p+1 => padTree (rowTree r p)

private def treeFinset (T : LabelTree) : Finset Index :=
  T.toList.toFinset.map labelEquiv.toEmbedding

private theorem mem_treeFinset (T : LabelTree) (p : LatticeLabel) :
    labelEquiv p ∈ treeFinset T ↔ p ∈ T := by
  rw [treeFinset, show labelEquiv p = labelEquiv.toEmbedding p by rfl, Finset.mem_map',
    List.mem_toFinset, Std.TreeSet.mem_toList]

private theorem treeFinset_card (T : LabelTree) : (treeFinset T).card = T.size := by
  have h : T.toList.Nodup := T.distinct_toList.imp (fun h hEq => h (by simp [hEq]))
  rw [treeFinset, Finset.card_map, List.toFinset_card_of_nodup h, Std.TreeSet.length_toList]

private theorem seedTree_sound (i : Fin 14) :
    treeFinset (seedTree (windowRow i)) =
      class52Seed (windowRow i).gamma1 (windowRow i).gamma2 (windowRow i).upper := by
  apply Finset.ext
  intro r
  obtain ⟨p, rfl⟩ := labelEquiv.surjective r
  rw [mem_treeFinset, seedTree, Std.TreeSet.mem_ofList, List.contains_iff_mem, List.mem_filter,
    decide_eq_true_eq, diagonal100_le_iff]
  change (p ∈ seedGrid ∧ ((labelEquiv p) 0 ≠ 0 ∧ _)) ↔ _
  constructor
  · intro h
    exact (mem_class52Seed_iff _ _ _ _ (windowRow_gamma1_range i) (windowRow_gamma2_range i)
      (windowRow_upper_le i)).mpr h.2
  · intro h
    exact ⟨(mem_seedGrid _).mpr (seed_coordinate_bounds h),
      (mem_class52Seed_iff _ _ _ _ (windowRow_gamma1_range i) (windowRow_gamma2_range i)
        (windowRow_upper_le i)).mp h⟩

private theorem padTree_sound (T : LabelTree) :
    treeFinset (padTree T) = class52Pad (treeFinset T) := by
  apply Finset.ext
  intro r
  obtain ⟨p, rfl⟩ := labelEquiv.surjective r
  rw [mem_treeFinset, padTree, Std.TreeSet.mem_ofList, List.contains_iff_mem, List.mem_filter,
    decide_eq_true_eq, List.mem_flatMap, mem_class52Pad_iff]
  constructor
  · rintro ⟨⟨a,ha,hp⟩,hn⟩
    obtain ⟨b,hb,hadd⟩ := List.mem_map.mp hp
    have hd := (mem_differenceList_iff b).mp hb
    obtain ⟨j,d,hd,e,he,hde⟩ := (mem_class52StencilDifferences_iff _).mp hd
    have hAE := congrArg labelEquiv hadd
    rw [labelEquiv_add, ← hde] at hAE
    exact ⟨hn, Or.inr ⟨labelEquiv a, (mem_treeFinset _ _).mpr (Std.TreeSet.mem_toList.mp ha),
      j, d, hd, e, he, hAE⟩⟩
  · rintro ⟨hn,hp|⟨r,hr,j,d,hd,e,he,hre⟩⟩
    · have hz : (0 : LatticeLabel) ∈ differenceList := by decide
      exact ⟨⟨p, Std.TreeSet.mem_toList.mpr ((mem_treeFinset _ _).mp hp),
        List.mem_map.mpr ⟨0,hz,add_zero _⟩⟩,hn⟩
    · obtain ⟨a, rfl⟩ := labelEquiv.surjective r
      obtain ⟨b, hb⟩ := labelEquiv.surjective (d-e)
      have hDelta := (mem_class52StencilDifferences_iff (d-e)).mpr ⟨j,d,hd,e,he,rfl⟩
      rw [← hb, ← labelEquiv_add] at hre
      exact ⟨⟨a, Std.TreeSet.mem_toList.mpr ((mem_treeFinset _ _).mp hr),
        List.mem_map.mpr ⟨b,(mem_differenceList_iff b).mpr (hb ▸ hDelta),
          labelEquiv.injective hre⟩⟩,hn⟩

private theorem rowTree_sound (i : Fin 14) (p : ℕ) :
    treeFinset (rowTree (windowRow i) p) =
      class52Padded (windowRow i).gamma1 (windowRow i).gamma2 (windowRow i).upper p := by
  induction p with
  | zero => exact seedTree_sound i
  | succ p ih => rw [rowTree, class52Padded, padTree_sound, ih]

/-- Executable cardinality of the padded set of one literal table row. -/
def computedWindowRowSize (i : Fin 14) : ℕ :=
  (rowTree (windowRow i) (windowRow i).padding).size

/-- The reflected integer computation counts exactly the mathematical
padded set used by the physical matrix. -/
theorem windowRow_padded_card_eq_computed (i : Fin 14) :
    (class52Padded (windowRow i).gamma1 (windowRow i).gamma2 (windowRow i).upper
      (windowRow i).padding).card = computedWindowRowSize i := by
  rw [← rowTree_sound i, treeFinset_card]
  rfl

/-- Separate the general correctness proof from the evaluation of one
particular input row. -/
theorem windowRow_padded_card_of_check (i : Fin 14)
    (h : computedWindowRowSize i = (windowRow i).matrixSize) :
    (class52Padded (windowRow i).gamma1 (windowRow i).gamma2 (windowRow i).upper
      (windowRow i).padding).card = (windowRow i).matrixSize :=
  (windowRow_padded_card_eq_computed i).trans h

end PeriodicAcoustic.Class52
