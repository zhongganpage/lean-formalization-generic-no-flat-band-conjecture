import PeriodicAcoustic.Class59ResonantGeometry

/-! Connected components of the high transverse detuning graph and the exact
detuning floor on the entries between distinct components. -/

namespace PeriodicAcoustic.Class59

def highTransverse (β : TransversePhase) (e : ℝ) (m : TransverseMode) : Prop :=
  e - (diskWidth : ℝ) ≤ freeTransverseEnergy β m

def highResonantNeighbor (β : TransversePhase) (e : ℝ) (m n : TransverseMode) : Prop :=
  highTransverse β e m ∧ highTransverse β e n ∧ ∃ i, resonantEdge β m n i

def highResonantComponent (β : TransversePhase) (e : ℝ) : TransverseMode → TransverseMode → Prop :=
  Relation.ReflTransGen (highResonantNeighbor β e)

theorem resonantEdge_symm {β : TransversePhase} {m n : TransverseMode} {i : Fin 5}
    (h : resonantEdge β m n i) : resonantEdge β n m i := by
  obtain ⟨hShift,hGap⟩ := h
  constructor
  · rcases hShift with hShift | hShift
    · right
      rw [hShift,add_sub_cancel_right]
    · left
      rw [hShift,sub_add_cancel]
  · simpa only [abs_sub_comm] using hGap

theorem highResonantNeighbor_symm (β : TransversePhase) (e : ℝ) :
    ∀ ⦃m n⦄, highResonantNeighbor β e m n → highResonantNeighbor β e n m := by
  rintro m n ⟨hm,hn,i,hedge⟩
  exact ⟨hn,hm,i,resonantEdge_symm hedge⟩

theorem highResonantComponent_symm {β : TransversePhase} {e : ℝ} {m n : TransverseMode}
    (h : highResonantComponent β e m n) : highResonantComponent β e n m := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hEdge hInv => exact hInv.head (highResonantNeighbor_symm β e hEdge)

/-- The shifts at positions (0) and (1) share the horizontal direction. -/
def resonantDirection : Fin 5 → Fin 4 := ![0,0,1,2,3]

theorem shiftDet_eq_zero_iff_direction (i j : Fin 5) :
    shiftDet i j = 0 ↔ resonantDirection i = resonantDirection j := by
  have h : ∀ i j : Fin 5, shiftDet i j = 0 ↔ resonantDirection i = resonantDirection j := by
    decide +kernel
  exact h i j

/-- Determinant of the indicated source direction with the displacement
from (m) to (n). -/
def lineDet (i : Fin 5) (m n : TransverseMode) : ℤ :=
  resonantShift i 0*(n 1-m 1)-resonantShift i 1*(n 0-m 0)

private theorem lineDet_refl (i : Fin 5) (m : TransverseMode) : lineDet i m m = 0 := by
  simp [lineDet]

private theorem lineDet_add (i : Fin 5) (m n p : TransverseMode) :
    lineDet i m p = lineDet i m n + lineDet i n p := by
  unfold lineDet
  ring

private theorem lineDet_of_shift {m n : TransverseMode} {i j : Fin 5}
    (hDet : shiftDet i j = 0) (hShift : n = m+resonantShift j ∨ n = m-resonantShift j) :
    lineDet i m n = 0 := by
  rcases hShift with rfl|rfl
  · unfold shiftDet at hDet
    simp only [lineDet,Pi.add_apply]
    linear_combination hDet
  · unfold shiftDet at hDet
    simp only [lineDet,Pi.sub_apply]
    linear_combination -hDet

private theorem component_line_invariant (β : TransversePhase) (e : ℝ)
    (he : (comparisonCutoff : ℝ) ≤ e) {m m' n : TransverseMode} {i : Fin 5}
    (hm : highTransverse β e m) (hi : resonantEdge β m m' i)
    (hPath : highResonantComponent β e m n) :
    lineDet i m n = 0 ∧ ∀ p j, resonantEdge β n p j → shiftDet i j = 0 := by
  induction hPath with
  | refl =>
    exact ⟨lineDet_refl i m, fun p j h => no_independent_resonant_incident_shifts β e he m m' p i j hm hi h⟩
  | @tail n p _ hEdge hInv =>
    obtain ⟨_,hp,j,hj⟩ := hEdge
    obtain ⟨hLine,hDirection⟩ := hInv
    have hij := hDirection p j hj
    refine ⟨?_,?_⟩
    · rw [lineDet_add i m n p,hLine,lineDet_of_shift hij hj.1,add_zero]
    · intro q k hk
      have hjk := no_independent_resonant_incident_shifts β e he p n q j k hp (resonantEdge_symm hj) hk
      exact (shiftDet_eq_zero_iff_direction i k).mpr
        (((shiftDet_eq_zero_iff_direction i j).mp hij).trans ((shiftDet_eq_zero_iff_direction j k).mp hjk))

/-- Every high component is a singleton or lies in a line in one of the four
source directions. All internal displacements are parallel, regardless of
their detuning. -/
theorem highResonantComponent_singleton_or_line (β : TransversePhase) (e : ℝ)
    (he : (comparisonCutoff : ℝ) ≤ e) (m : TransverseMode) :
    (∀ n, highResonantComponent β e m n → n = m) ∨
      ∃ i : Fin 5, ∀ n p, highResonantComponent β e m n →
        highResonantComponent β e m p → lineDet i n p = 0 := by
  by_cases hNeighbor : ∃ n, highResonantNeighbor β e m n
  · right
    obtain ⟨m',hm,_,i,hi⟩ := hNeighbor
    refine ⟨i,fun n p hn hp => ?_⟩
    have hmn := (component_line_invariant β e he hm hi hn).1
    have hmp := (component_line_invariant β e he hm hi hp).1
    rw [lineDet_add i m n p,hmn,zero_add] at hmp
    exact hmp
  · left
    intro n hPath
    rcases hPath.cases_head with rfl | ⟨p,hmp,_⟩
    · rfl
    · exact (hNeighbor ⟨p,hmp⟩).elim

/-- A high-high material entry between different components has at least its
source detuning threshold. -/
theorem detuningThreshold_le_of_not_highResonantComponent (β : TransversePhase) (e : ℝ)
    {m n : TransverseMode} {i : Fin 5} (hm : highTransverse β e m)
    (hn : highTransverse β e n) (hShift : n = m+resonantShift i ∨ n = m-resonantShift i)
    (hDifferent : ¬ highResonantComponent β e m n) :
    (detuningThreshold i : ℝ) ≤ |freeTransverseEnergy β n-freeTransverseEnergy β m| := by
  apply le_of_not_gt
  intro hSmall
  exact hDifferent (Relation.ReflTransGen.single ⟨hm,hn,i,hShift,hSmall⟩)

end PeriodicAcoustic.Class59
