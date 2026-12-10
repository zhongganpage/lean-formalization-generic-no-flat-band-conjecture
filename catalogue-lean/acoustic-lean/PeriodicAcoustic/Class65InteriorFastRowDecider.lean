import PeriodicAcoustic.Class65InteriorBlockDecider
import PeriodicAcoustic.Class65InteriorFastLowRows
import PeriodicAcoustic.Class65InteriorIntegerHighRows

/-! The sparse row local evaluator tests the same literal inequalities
as the semantic certificate, with repeated geometry factored out. -/

namespace PeriodicAcoustic.Class65.DetuningRegime

open Class62

def interiorFastRowDecision (p : DetuningRegime) (i : DetuningRow) : Bool :=
  decide (10*(p.lowRowResponseFast p.witnessWeight i + p.highRowResponseInteger p.witnessWeight i) ≤
    p.ratioPPM*p.diagonalWeightMilli i.1*p.witnessWeight i)

theorem interiorFastRowDecision_eq (p : DetuningRegime) (i : DetuningRow) :
    p.interiorFastRowDecision i = p.interiorRowDecision i := by
  unfold interiorFastRowDecision interiorRowDecision
  rw [p.lowRowResponseFast_eq,p.highRowResponseInteger_eq]

def interiorFastBlockDecision (p : DetuningRegime) (a b : Fin 10) : Bool :=
  (List.range 10).all fun k =>
    let r := b.val*10+k
    if r < p.grid.width then
      let i := p.grid.row (a.val*p.grid.width+r)
      if i.2.natAbs ≤ p.checkedLayers then p.interiorFastRowDecision i else true
    else true

theorem interiorFastBlockDecision_eq (p : DetuningRegime) (a b : Fin 10) :
    p.interiorFastBlockDecision a b = p.interiorBlockDecision a b := by
  simp [interiorFastBlockDecision,interiorBlockDecision,p.interiorFastRowDecision_eq]

end PeriodicAcoustic.Class65.DetuningRegime
