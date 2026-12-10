import PeriodicAcoustic.Class62GlobalPhysicalLaurent
import PeriodicAcoustic.Class62DetuningGridIndex

/-! The sharpened high arithmetic with bounded local work at each output
row. The vertical label determines which value each finite slot can have. -/

namespace PeriodicAcoustic.Class62

open Class59 Class65

def highLaurentSlots : List HighLaurentSlot :=
  (List.finRange 4).flatMap fun n =>
    [false,true].flatMap fun d =>
      [false,true].flatMap fun b => sharpenedAxialHops.map (fun a => (n,d,b,a))

theorem highLaurentSlots_nodup : highLaurentSlots.Nodup := by decide +kernel

theorem highLaurentSlots_toFinset : highLaurentSlots.toFinset = Finset.univ := by decide +kernel

def highSlotVerticalAt (slot : HighLaurentSlot) (p : DetuningRow) : ℤ :=
  p.2 - (highSlotKey slot 0).1.2

/-- A pure list evaluator, with one candidate value of the free vertical
coordinate for each finite slot. -/
def localHighCoefficient (strip : ℕ) (k : HorizontalLaurentKey) : GaussianRat :=
  (highLaurentSlots.map fun slot =>
    let r := highSlotVerticalAt slot k.1
    if highSlotKey slot r = k then highSlotCoefficient strip slot r else 0).sum

theorem localHighCoefficient_eq_full (strip : ℕ) (k : HorizontalLaurentKey) :
    localHighCoefficient strip k = fullHighCoefficient strip k := by
  unfold localHighCoefficient fullHighCoefficient combinedVerticalCoefficient
  rw [← List.sum_toFinset _ highLaurentSlots_nodup, highLaurentSlots_toFinset]
  apply Finset.sum_congr rfl
  intro slot _
  by_cases h : highSlotKey slot (highSlotVerticalAt slot k.1) = k
  · have h' : highSlotKey slot (k.1.2-(highSlotKey slot 0).1.2) = k := h
    conv_lhs => rw [ite_eq_left h]
    conv_rhs => rw [ite_eq_left h']
    rfl
  · have h' : highSlotKey slot (k.1.2-(highSlotKey slot 0).1.2) ≠ k := h
    conv_lhs => rw [ite_eq_right h]
    conv_rhs => rw [ite_eq_right h']

def localHighKeys (p : DetuningRow) : List HorizontalLaurentKey :=
  ((highLaurentSlots.map (fun slot => highSlotKey slot (highSlotVerticalAt slot p))).filter
    (fun k => decide (k.1 = p))).eraseDups

theorem mem_localHighKeys_iff (p : DetuningRow) (k : HorizontalLaurentKey) :
    k ∈ localHighKeys p ↔ k.1 = p ∧ ∃ slot r, highSlotKey slot r = k := by
  unfold localHighKeys
  rw [List.mem_eraseDups]
  constructor
  · intro h
    obtain ⟨hm,hp⟩ := List.mem_filter.mp h
    obtain ⟨slot,_,he⟩ := List.mem_map.mp hm
    exact ⟨of_decide_eq_true hp, slot, highSlotVerticalAt slot p, he⟩
  · rintro ⟨hp,slot,r,hr⟩
    have hs := highSlotKey_outputVert slot r
    rw [hr,hp] at hs
    have he : r = highSlotVerticalAt slot p := by unfold highSlotVerticalAt; omega
    refine List.mem_filter.mpr ⟨?_, by simp [hp]⟩
    exact List.mem_map.mpr ⟨slot, by
      rw [← List.mem_toFinset, highLaurentSlots_toFinset]
      exact Finset.mem_univ _, he ▸ hr⟩

theorem localHighCoefficient_zero_off_keys (strip : ℕ) (k : HorizontalLaurentKey)
    (hk : k ∉ localHighKeys k.1) : localHighCoefficient strip k = 0 := by
  unfold localHighCoefficient
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨slot,_,rfl⟩ := List.mem_map.mp hz
  apply ite_eq_right
  intro h
  exact hk ((mem_localHighKeys_iff k.1 k).mpr ⟨rfl,slot,_,h⟩)

def localHighRowResponse (g : DetuningGrid) (x : Array ℕ) (i : ℕ) : ℕ :=
  ((localHighKeys (g.row i)).map fun k =>
    sharpenedRoundedModulus (localHighCoefficient g.strip k) * x.getD (g.index k.2.1) 0).sum

end PeriodicAcoustic.Class62

