import PeriodicAcoustic.Class62PreliminaryAmbientGeometry

/-! A crossing only touches a fixed four-layer window. Low placements
are contained in the narrow strip, and exterior placements have vertical
distance at most two. -/

namespace PeriodicAcoustic.Class62

structure PreliminaryPlacementBounds (r : ℤ) (a b : DetuningRow) : Prop where
  leftAxial : -5 ≤ a.1 ∧ a.1 ≤ 4
  rightAxial : -5 ≤ b.1 ∧ b.1 ≤ 4
  leftLayer : r-2 ≤ a.2 ∧ a.2 ≤ r+1
  rightLayer : r-2 ≤ b.2 ∧ b.2 ≤ r+1
  lowLayers : r.natAbs ≤ 19 ∧ (r-1).natAbs ≤ 19 → a.2.natAbs ≤ 20 ∧ b.2.natAbs ≤ 20
  exteriorDistance : ¬ (r.natAbs ≤ 19 ∧ (r-1).natAbs ≤ 19) → (a.2-b.2).natAbs ≤ 2

theorem preliminaryRawPair_bounds {n r : ℤ} {t : PreliminaryPlacement}
    (hn : -1 ≤ n ∧ n ≤ 2)
    (ht : t ∈ preliminaryProcedurePairsWith preliminaryGrid preliminaryRawForceData n r) :
    PreliminaryPlacementBounds r t.1 t.2.1 := by
  have hU (u : DetuningRow × ℕ) (hu : u ∈ preliminaryRawForceData (n,r)) :=
    preliminaryRawForceData_bounds (p := (n,r)) (a := u) (by dsimp only; omega) hu
  have hV (v : DetuningRow × ℕ) (hv : v ∈ preliminaryRawForceData (n-2,r-1)) :=
    preliminaryRawForceData_bounds (p := (n-2,r-1)) (a := v) (by dsimp only; omega) hv
  unfold preliminaryProcedurePairsWith at ht
  dsimp only at ht
  change t ∈ (if r.natAbs ≤ 19 ∧ (r-1).natAbs ≤ 19 then _ else _) at ht
  split at ht
  · rename_i hLow
    obtain ⟨u,hu,ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
    obtain ⟨huL,huR,huV⟩ := hU u hu
    obtain ⟨hvL,hvR,hvV⟩ := hV v hv
    dsimp only at huV hvV
    exact ⟨⟨huL,huR⟩, ⟨hvL,hvR⟩, by dsimp only; omega, by dsimp only; omega,
      by intro h; dsimp only; omega, fun h => (h hLow).elim⟩
  · rename_i hHigh
    rcases List.mem_append.mp ht with h | h
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      obtain ⟨huL,huR,huV⟩ := hU u hu
      dsimp only at huV
      exact ⟨⟨huL,huR⟩, by dsimp only; omega, by dsimp only; omega,
        by dsimp only; omega, fun h => (hHigh h).elim, by intro _; dsimp only; omega⟩
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      obtain ⟨hvL,hvR,hvV⟩ := hV v hv
      dsimp only at hvV
      exact ⟨⟨hvL,hvR⟩, by dsimp only; omega, by dsimp only; omega,
        by dsimp only; omega, fun h => (hHigh h).elim, by intro _; dsimp only; omega⟩

theorem preliminaryRawPair_inside_of_either_interior {n r : ℤ} {t : PreliminaryPlacement}
    (hn : -1 ≤ n ∧ n ≤ 2)
    (ht : t ∈ preliminaryProcedurePairsWith preliminaryGrid preliminaryRawForceData n r)
    (hInterior : t.1.2.natAbs ≤ 31 ∨ t.2.1.2.natAbs ≤ 31) :
    preliminaryGrid.contains t.1 = true ∧ preliminaryGrid.contains t.2.1 = true := by
  have h := preliminaryRawPair_bounds hn ht
  have hVertical : t.1.2.natAbs ≤ 33 ∧ t.2.1.2.natAbs ≤ 33 := by
    by_cases hLow : r.natAbs ≤ 19 ∧ (r-1).natAbs ≤ 19
    · obtain ⟨h1,h2⟩ := h.lowLayers hLow
      omega
    · have hDist := h.exteriorDistance hLow
      omega
  exact ⟨(preliminaryGrid.contains_eq_true_iff _).mpr ⟨h.leftAxial.1,h.leftAxial.2,hVertical.1⟩,
    (preliminaryGrid.contains_eq_true_iff _).mpr ⟨h.rightAxial.1,h.rightAxial.2,hVertical.2⟩⟩

theorem preliminaryRawPair_frozen_of_either_tail {n r : ℤ} {t : PreliminaryPlacement}
    (hn : -1 ≤ n ∧ n ≤ 2)
    (ht : t ∈ preliminaryProcedurePairsWith preliminaryGrid preliminaryRawForceData n r)
    (hTail : 31 ≤ t.1.2.natAbs ∨ 31 ≤ t.2.1.2.natAbs) :
    28 ≤ t.1.2.natAbs ∧ 28 ≤ t.2.1.2.natAbs := by
  have h := preliminaryRawPair_bounds hn ht
  by_cases hLow : r.natAbs ≤ 19 ∧ (r-1).natAbs ≤ 19
  · obtain ⟨h1,h2⟩ := h.lowLayers hLow
    omega
  · have hDist := h.exteriorDistance hLow
    omega

#print axioms preliminaryRawPair_bounds
#print axioms preliminaryRawPair_inside_of_either_interior
#print axioms preliminaryRawPair_frozen_of_either_tail

end PeriodicAcoustic.Class62
