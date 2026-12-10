import PeriodicAcoustic.Class65InteriorRowDecider

/-! Disjoint blocks of ten vertical indices permit bounded, independent
kernel checks for the finite Class 65 interior comparisons. -/

namespace PeriodicAcoustic.Class65.DetuningRegime

open Class62

def interiorBlockDecision (p : DetuningRegime) (a b : Fin 10) : Bool :=
  (List.range 10).all fun k =>
    let r := b.val*10+k
    if r < p.grid.width then
      let i := p.grid.row (a.val*p.grid.width+r)
      if i.2.natAbs ≤ p.checkedLayers then p.interiorRowDecision i else true
    else true

theorem interiorAxialDecision_of_blocks (p : DetuningRegime) (a : Fin 10)
    (h : ∀ b : Fin 10, p.interiorBlockDecision a b = true) :
    p.interiorAxialDecision a = true := by
  unfold interiorAxialDecision
  apply List.all_eq_true.mpr
  intro r hr
  have hr' := List.mem_range.mp hr
  have hw : p.grid.width ≤ 100 := by cases p <;> decide +kernel
  let b : Fin 10 := ⟨r/10,by omega⟩
  let k := r%10
  have hk : k < 10 := Nat.mod_lt _ (by decide)
  have hEq : b.val*10+k = r := by
    dsimp [b,k]
    rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
  have hB := List.all_eq_true.mp (h b) k (List.mem_range.mpr hk)
  dsimp only at hB
  rw [hEq,ite_eq_left hr'] at hB
  exact hB

theorem interiorCheck_of_blockDecisions (p : DetuningRegime)
    (h : ∀ a b : Fin 10, p.interiorBlockDecision a b = true)
    (i : Fin p.grid.size) (hi : (p.grid.row i).2.natAbs ≤ p.checkedLayers) :
    p.interiorRowCheck (p.grid.row i) :=
  p.interiorCheck_of_axialDecisions (fun a => p.interiorAxialDecision_of_blocks a (h a)) i hi

end PeriodicAcoustic.Class65.DetuningRegime
