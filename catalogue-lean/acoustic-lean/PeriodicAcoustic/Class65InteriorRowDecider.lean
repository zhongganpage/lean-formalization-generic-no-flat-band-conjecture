import PeriodicAcoustic.Class65InteriorWindowEndpoint

/-! A small independent decision problem for each of the ten axial
blocks of the literal interior certificate. -/

namespace PeriodicAcoustic.Class65.DetuningRegime

open Class62

def interiorRowDecision (p : DetuningRegime) (i : DetuningRow) : Bool :=
  decide (10*(p.lowRowResponseNat p.witnessWeight i + p.highRowResponseNat p.witnessWeight i) ≤
    p.ratioPPM*p.diagonalWeightMilli i.1*p.witnessWeight i)

theorem interiorRowDecision_eq_true_iff (p : DetuningRegime) (i : DetuningRow) :
    p.interiorRowDecision i = true ↔ p.interiorRowCheck i := by
  simp [interiorRowDecision,interiorRowCheck]

def interiorAxialDecision (p : DetuningRegime) (n : Fin 10) : Bool :=
  (List.range p.grid.width).all fun r =>
    let i := p.grid.row (n.val*p.grid.width+r)
    if i.2.natAbs ≤ p.checkedLayers then p.interiorRowDecision i else true

theorem interiorCheck_of_axialDecisions (p : DetuningRegime)
    (h : ∀ n : Fin 10, p.interiorAxialDecision n = true)
    (i : Fin p.grid.size) (hi : (p.grid.row i).2.natAbs ≤ p.checkedLayers) :
    p.interiorRowCheck (p.grid.row i) := by
  let a := i.val/p.grid.width
  let r := i.val%p.grid.width
  have ha : a < 10 := (Nat.div_lt_iff_lt_mul p.grid.width_pos).mpr
    (by simpa [DetuningGrid.size,Nat.mul_comm] using i.isLt)
  have hr : r < p.grid.width := Nat.mod_lt _ p.grid.width_pos
  let n : Fin 10 := ⟨a,ha⟩
  have he : n.val*p.grid.width+r = i.val := by
    dsimp [n,a,r]
    rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
  have hAx := List.all_eq_true.mp (h n) r (List.mem_range.mpr hr)
  dsimp only at hAx
  rw [he,ite_eq_left hi] at hAx
  exact (p.interiorRowDecision_eq_true_iff _).mp hAx

end PeriodicAcoustic.Class65.DetuningRegime
