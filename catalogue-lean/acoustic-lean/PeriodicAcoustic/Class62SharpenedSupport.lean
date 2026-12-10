import PeriodicAcoustic.Class62SharpenedHighEdgeSum
import PeriodicAcoustic.Class62RoundedPhysicalEdges
import PeriodicAcoustic.Class62DetuningGridIndex

/-! Every entry used in the checked inner rows is present in the principal
coefficient array. The same literal band also keeps the low-strip errors
away from the outer continuation. -/

namespace PeriodicAcoustic.Class62

open Class59

theorem sharpenedAxialRow_label_bounds (p : DetuningRow) (t : DetuningRow × ℤ × GaussianRat)
    (ht : t ∈ sharpenedAxialRow p) :
    (t.1.1-p.1).natAbs ≤ 2 ∧ (t.1.2-p.2).natAbs ≤ 1 := by
  unfold sharpenedAxialRow at ht
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp ht
  have ha := axialHopLabel_axial_le a
  have hv := axialHopLabel_vertical_le a
  dsimp
  omega

private theorem orientedSharpenedTerms_bounds (i j : DetuningRow)
    (hi : -3 ≤ i.1 ∧ i.1 ≤ 2) (hj : -3 ≤ j.1 ∧ j.1 ≤ 2)
    {r : ℤ} (hIr : r-1 ≤ i.2 ∧ i.2 ≤ r) (hJr : r-1 ≤ j.2 ∧ j.2 ≤ r)
    (x : GaussianRat) (t : HorizontalLaurentTerm) (ht : t ∈ orientedSharpenedTerms i j x) :
    (-5 ≤ t.1.1 ∧ t.1.1 ≤ 4) ∧ (-5 ≤ t.2.1.1 ∧ t.2.1.1 ≤ 4) ∧
      (t.1.2-t.2.1.2).natAbs ≤ 2 ∧ r-2 ≤ t.1.2 ∧ t.1.2 ≤ r+1 := by
  unfold orientedSharpenedTerms at ht
  rcases List.mem_append.mp ht with h | h
  · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
    have hb := sharpenedAxialRow_label_bounds i w hw
    obtain ⟨p,h,a⟩ := w
    dsimp at *
    constructor
    · omega
    constructor
    · omega
    omega
  · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
    have hb := sharpenedAxialRow_label_bounds j w hw
    obtain ⟨p,h,a⟩ := w
    dsimp at *
    constructor
    · omega
    constructor
    · omega
    omega

theorem sharpenedHighEdgeTerms_bounds (n r : ℤ) (hn : -1 ≤ n ∧ n ≤ 2)
    (t : HorizontalLaurentTerm) (ht : t ∈ sharpenedHighEdgeTerms n r) :
    (-5 ≤ t.1.1 ∧ t.1.1 ≤ 4) ∧ (-5 ≤ t.2.1.1 ∧ t.2.1.1 ≤ 4) ∧
      (t.1.2-t.2.1.2).natAbs ≤ 2 ∧ r-2 ≤ t.1.2 ∧ t.1.2 ≤ r+1 := by
  unfold sharpenedHighEdgeTerms at ht
  rcases List.mem_append.mp ht with h | h
  · exact orientedSharpenedTerms_bounds (n,r) (n-2,r-1) (by dsimp; omega) (by dsimp; omega)
      (by dsimp; omega) (by dsimp; omega) _ t h
  · exact orientedSharpenedTerms_bounds (n-2,r-1) (n,r) (by dsimp; omega) (by dsimp; omega)
      (by dsimp; omega) (by dsimp; omega) _ t h

/-- All entries in an interior row two steps from the boundary are contained
in the original generated box. Their edge tops are in the same replay loop. -/
theorem sharpenedHighEdge_interior_present (g : DetuningGrid) (n r : ℤ)
    (hn : -1 ≤ n ∧ n ≤ 2) (t : HorizontalLaurentTerm) (ht : t ∈ sharpenedHighEdgeTerms n r)
    (hi : t.1.2.natAbs+2 ≤ g.radius)
    (hHigh : ¬ (r.natAbs ≤ g.strip ∧ (r-1).natAbs ≤ g.strip)) :
    g.contains t.1 = true ∧ g.contains t.2.1 = true ∧
      t ∈ sharpenedPhysicalHighTerms g := by
  obtain ⟨hOut,hIn,hBand,hrlo,hrhi⟩ := sharpenedHighEdgeTerms_bounds n r hn t ht
  have hp : g.contains t.1 = true :=
    (DetuningGrid.contains_eq_true_iff g _).mpr ⟨hOut.1,hOut.2,by omega⟩
  have hq : g.contains t.2.1 = true :=
    (DetuningGrid.contains_eq_true_iff g _).mpr ⟨hIn.1,hIn.2,by omega⟩
  refine ⟨hp,hq,?_⟩
  unfold sharpenedPhysicalHighTerms
  apply List.mem_filter.mpr
  refine ⟨?_, by simp [hp,hq]⟩
  apply List.mem_flatMap.mpr
  let n0 := (n+1).toNat
  have hn0 : (n0 : ℤ)-1 = n := by dsimp [n0]; omega
  have hnMem : n0 ∈ List.range 4 := List.mem_range.mpr (by dsimp [n0]; omega)
  refine ⟨n0,hnMem,?_⟩
  apply List.mem_flatMap.mpr
  let r0 := (r+(g.radius : ℤ)).toNat
  have hrlo' : -(g.radius : ℤ) ≤ r := by omega
  have hrhi' : r ≤ (g.radius : ℤ)+1 := by omega
  have hr0 : (r0 : ℤ)-(g.radius : ℤ) = r := by dsimp [r0]; omega
  have hrMem : r0 ∈ List.range (g.width+1) := List.mem_range.mpr (by
    dsimp [r0, DetuningGrid.width]
    omega)
  exact ⟨r0,hrMem,by simpa [hn0, hr0, hHigh, sharpenedHighEdgeTerms] using ht⟩

theorem forceInput_vertical_le_one (p : DetuningRow) (k : ForceOffset) :
    ((forceInput p k).2-p.2).natAbs ≤ 1 := by
  have h := k.2.isLt
  unfold forceInput
  dsimp
  omega

theorem forceInput_inside_widened_strip (p : DetuningRow) (k : ForceOffset) (K : ℕ)
    (hp : p.2.natAbs ≤ K) : (forceInput p k).2.natAbs ≤ K+1 := by
  have h := forceInput_vertical_le_one p k
  omega

end PeriodicAcoustic.Class62

