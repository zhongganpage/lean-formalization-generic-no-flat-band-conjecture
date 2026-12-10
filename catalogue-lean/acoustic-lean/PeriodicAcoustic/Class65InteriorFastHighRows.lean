import PeriodicAcoustic.Class65InteriorHighRows

/-! Geometry of the finite row-local Laurent groups. Slots sharing a
relative key are compiled once and reused at every vertical layer. -/

open scoped BigOperators

namespace PeriodicAcoustic.Class65.DetuningRegime

open Class62

abbrev RelativeLaurentKey := ℤ × ℤ × ℤ
abbrev RelativeLaurentGroup := RelativeLaurentKey × List HighLaurentSlot

private def relativeSlotKey (s : HighLaurentSlot) : ℤ × RelativeLaurentKey :=
  let k := highLaurentSlotKey s 0
  (k.1.1,k.2.1.1,k.2.1.2-k.1.2,k.2.2)

private def translatedKey (r : ℤ) (k : ℤ × RelativeLaurentKey) : HorizontalLaurentKey :=
  ((k.1,r),(k.2.1,r+k.2.2.1),k.2.2.2)

private theorem translatedKey_injective (r : ℤ) : Function.Injective (translatedKey r) := by
  intro a b h
  have hn := congrArg (fun k : HorizontalLaurentKey => k.1.1) h
  have hm := congrArg (fun k : HorizontalLaurentKey => k.2.1.1) h
  have hv := congrArg (fun k : HorizontalLaurentKey => k.2.1.2) h
  have hh := congrArg (fun k : HorizontalLaurentKey => k.2.2) h
  change r+a.2.2.1 = r+b.2.2.1 at hv
  exact Prod.ext hn (Prod.ext hm (Prod.ext (by omega) hh))

private theorem slotKeyAt_eq_translatedKey (i : DetuningRow) (s : HighLaurentSlot) :
    slotKeyAt i s = translatedKey i.2 (relativeSlotKey s) := by
  rw [slotKeyAt,highLaurentSlotKey_translate]
  let k := highLaurentSlotKey s 0
  change ((k.1.1,i.2-k.1.2+k.1.2),(k.2.1.1,i.2-k.1.2+k.2.1.2),k.2.2) =
    ((k.1.1,i.2),(k.2.1.1,i.2+(k.2.1.2-k.1.2)),k.2.2)
  exact Prod.ext (Prod.ext rfl (by change i.2-k.1.2+k.1.2 = i.2; omega))
    (Prod.ext (Prod.ext rfl (by change i.2-k.1.2+k.2.1.2 = i.2+(k.2.1.2-k.1.2); omega)) rfl)

def rowLaurentGroups (a : Fin 10) : List RelativeLaurentGroup :=
  match a.val with
  | 0 => []
  | 1 => [
    ((0,2,0),[(0,true,false,some (8,false))])
  ]
  | 2 => [
    ((0,1,-1),[(0,true,false,some (2,false))]),
    ((0,1,0),[(0,true,false,some (3,false))]),
    ((0,1,-2),[(0,true,false,some (4,false))]),
    ((0,2,-1),[(0,true,false,some (5,false))]),
    ((0,2,0),[(0,true,false,some (6,false))]),
    ((0,2,-2),[(0,true,false,some (7,false))]),
    ((1,2,0),[(1,true,false,some (8,false))])
  ]
  | 3 => [
    ((-2,0,0),[(0,false,false,some (8,false)), (0,true,true,some (8,false))]),
    ((0,1,0),[(0,true,false,none), (0,true,true,none)]),
    ((0,1,-1),[(0,true,false,some (0,false)), (0,true,true,some (0,true))]),
    ((0,1,1),[(0,true,false,some (0,true)), (0,true,true,some (0,false))]),
    ((0,2,-1),[(0,true,false,some (1,false)), (0,true,true,some (1,true))]),
    ((0,0,1),[(0,true,false,some (1,true)), (0,true,true,some (1,false))]),
    ((-1,1,1),[(0,true,true,some (2,false))]),
    ((1,1,-1),[(0,true,true,some (2,true)), (1,true,false,some (2,false))]),
    ((-1,1,0),[(0,true,true,some (3,false))]),
    ((1,1,0),[(0,true,true,some (3,true)), (1,true,false,some (3,false))]),
    ((-1,1,2),[(0,true,true,some (4,false))]),
    ((1,1,-2),[(0,true,true,some (4,true)), (1,true,false,some (4,false))]),
    ((-1,0,1),[(0,true,true,some (5,false))]),
    ((1,2,-1),[(0,true,true,some (5,true)), (1,true,false,some (5,false))]),
    ((-1,0,0),[(0,true,true,some (6,false))]),
    ((1,2,0),[(0,true,true,some (6,true)), (1,true,false,some (6,false))]),
    ((-1,0,2),[(0,true,true,some (7,false))]),
    ((1,2,-2),[(0,true,true,some (7,true)), (1,true,false,some (7,false))]),
    ((2,2,0),[(0,true,true,some (8,true))])
  ]
  | 4 => [
    ((-2,-1,-1),[(0,false,false,some (2,false))]),
    ((-2,-1,0),[(0,false,false,some (3,false))]),
    ((-2,-1,-2),[(0,false,false,some (4,false))]),
    ((-2,0,-1),[(0,false,false,some (5,false))]),
    ((-2,0,0),[(0,false,false,some (6,false))]),
    ((-2,0,-2),[(0,false,false,some (7,false))]),
    ((0,1,1),[(0,true,false,some (2,true)), (1,true,true,some (2,false))]),
    ((0,1,0),[(0,true,false,some (3,true)), (1,true,true,some (3,false))]),
    ((0,1,2),[(0,true,false,some (4,true)), (1,true,true,some (4,false))]),
    ((0,0,1),[(0,true,false,some (5,true)), (1,true,true,some (5,false))]),
    ((0,0,0),[(0,true,false,some (6,true)), (1,true,true,some (6,false))]),
    ((0,0,2),[(0,true,false,some (7,true)), (1,true,true,some (7,false))]),
    ((-1,0,0),[(1,false,false,some (8,false)), (1,true,true,some (8,false))]),
    ((1,1,0),[(1,true,false,none), (1,true,true,none)]),
    ((1,1,-1),[(1,true,false,some (0,false)), (1,true,true,some (0,true))]),
    ((1,1,1),[(1,true,false,some (0,true)), (1,true,true,some (0,false))]),
    ((1,2,-1),[(1,true,false,some (1,false)), (1,true,true,some (1,true))]),
    ((1,0,1),[(1,true,false,some (1,true)), (1,true,true,some (1,false))]),
    ((2,1,-1),[(1,true,true,some (2,true))]),
    ((2,1,0),[(1,true,true,some (3,true))]),
    ((2,1,-2),[(1,true,true,some (4,true))]),
    ((2,2,-1),[(1,true,true,some (5,true))]),
    ((2,2,0),[(1,true,true,some (6,true))]),
    ((2,2,-2),[(1,true,true,some (7,true))]),
    ((3,2,0),[(1,true,true,some (8,true))])
  ]
  | 5 => [
    ((-2,-1,0),[(0,false,false,none), (0,false,true,none)]),
    ((-2,-1,-1),[(0,false,false,some (0,false)), (0,false,true,some (0,true))]),
    ((-2,-1,1),[(0,false,false,some (0,true)), (0,false,true,some (0,false))]),
    ((-2,0,-1),[(0,false,false,some (1,false)), (0,false,true,some (1,true))]),
    ((-2,-2,1),[(0,false,false,some (1,true)), (0,false,true,some (1,false))]),
    ((-3,-1,1),[(0,false,true,some (2,false))]),
    ((-1,-1,-1),[(0,false,true,some (2,true)), (1,false,false,some (2,false))]),
    ((-3,-1,0),[(0,false,true,some (3,false))]),
    ((-1,-1,0),[(0,false,true,some (3,true)), (1,false,false,some (3,false))]),
    ((-3,-1,2),[(0,false,true,some (4,false))]),
    ((-1,-1,-2),[(0,false,true,some (4,true)), (1,false,false,some (4,false))]),
    ((-3,-2,1),[(0,false,true,some (5,false))]),
    ((-1,0,-1),[(0,false,true,some (5,true)), (1,false,false,some (5,false))]),
    ((-3,-2,0),[(0,false,true,some (6,false))]),
    ((-1,0,0),[(0,false,true,some (6,true)), (1,false,false,some (6,false))]),
    ((-3,-2,2),[(0,false,true,some (7,false))]),
    ((-1,0,-2),[(0,false,true,some (7,true)), (1,false,false,some (7,false))]),
    ((-4,-2,0),[(0,false,true,some (8,false))]),
    ((0,0,0),[(0,false,true,some (8,true)), (0,true,false,some (8,true))]),
    ((1,1,1),[(1,true,false,some (2,true))]),
    ((1,1,0),[(1,true,false,some (3,true))]),
    ((1,1,2),[(1,true,false,some (4,true))]),
    ((1,0,1),[(1,true,false,some (5,true))]),
    ((1,0,0),[(1,true,false,some (6,true))]),
    ((1,0,2),[(1,true,false,some (7,true))])
  ]
  | 6 => [
    ((-2,-1,1),[(0,false,false,some (2,true)), (1,false,true,some (2,false))]),
    ((-2,-1,0),[(0,false,false,some (3,true)), (1,false,true,some (3,false))]),
    ((-2,-1,2),[(0,false,false,some (4,true)), (1,false,true,some (4,false))]),
    ((-2,-2,1),[(0,false,false,some (5,true)), (1,false,true,some (5,false))]),
    ((-2,-2,0),[(0,false,false,some (6,true)), (1,false,true,some (6,false))]),
    ((-2,-2,2),[(0,false,false,some (7,true)), (1,false,true,some (7,false))]),
    ((-1,-1,0),[(1,false,false,none), (1,false,true,none)]),
    ((-1,-1,-1),[(1,false,false,some (0,false)), (1,false,true,some (0,true))]),
    ((-1,-1,1),[(1,false,false,some (0,true)), (1,false,true,some (0,false))]),
    ((-1,0,-1),[(1,false,false,some (1,false)), (1,false,true,some (1,true))]),
    ((-1,-2,1),[(1,false,false,some (1,true)), (1,false,true,some (1,false))]),
    ((0,-1,-1),[(1,false,true,some (2,true))]),
    ((0,-1,0),[(1,false,true,some (3,true))]),
    ((0,-1,-2),[(1,false,true,some (4,true))]),
    ((0,0,-1),[(1,false,true,some (5,true))]),
    ((0,0,0),[(1,false,true,some (6,true))]),
    ((0,0,-2),[(1,false,true,some (7,true))]),
    ((-3,-2,0),[(1,false,true,some (8,false))]),
    ((1,0,0),[(1,false,true,some (8,true)), (1,true,false,some (8,true))])
  ]
  | 7 => [
    ((-2,-2,0),[(0,false,false,some (8,true))]),
    ((-1,-1,1),[(1,false,false,some (2,true))]),
    ((-1,-1,0),[(1,false,false,some (3,true))]),
    ((-1,-1,2),[(1,false,false,some (4,true))]),
    ((-1,-2,1),[(1,false,false,some (5,true))]),
    ((-1,-2,0),[(1,false,false,some (6,true))]),
    ((-1,-2,2),[(1,false,false,some (7,true))])
  ]
  | 8 => [
    ((-1,-2,0),[(1,false,false,some (8,true))])
  ]
  | 9 => []
  | _ => []

private def rowRelativeKeys (n : ℤ) : Finset RelativeLaurentKey :=
  ((Finset.univ : Finset HighLaurentSlot).filter (fun s => (relativeSlotKey s).1 = n)).image
    (fun s => (relativeSlotKey s).2)

private def matchingSlots (n : ℤ) (k : RelativeLaurentKey) : Finset HighLaurentSlot :=
  (Finset.univ : Finset HighLaurentSlot).filter (fun s => relativeSlotKey s = (n,k))

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem rowLaurentGroups_keys (a : Fin 10) :
    ((rowLaurentGroups a).map Prod.fst).Nodup ∧
      ((rowLaurentGroups a).map Prod.fst).toFinset = rowRelativeKeys ((a.val : ℤ)-5) := by
  fin_cases a <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem rowLaurentGroups_slots (a : Fin 10) :
    (rowLaurentGroups a).all (fun g => (@decide g.2.Nodup (List.nodupDecidable g.2)) &&
      decide (g.2.toFinset = matchingSlots ((a.val : ℤ)-5) g.1)) = true := by
  fin_cases a <;> decide +kernel

private theorem highRowKeys_eq_image_relativeKeys (i : DetuningRow) :
    highRowKeys i = (rowRelativeKeys i.1).image (fun k => translatedKey i.2 (i.1,k)) := by
  apply Finset.ext
  intro k
  constructor
  · intro hk
    obtain ⟨hk,hout⟩ := Finset.mem_filter.mp hk
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hk
    rw [slotKeyAt_eq_translatedKey] at hout
    have hs : (relativeSlotKey s).1 = i.1 := congrArg Prod.fst hout
    apply Finset.mem_image.mpr
    refine ⟨(relativeSlotKey s).2,Finset.mem_image.mpr ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩,rfl⟩,?_⟩
    rw [slotKeyAt_eq_translatedKey]
    exact congrArg (translatedKey i.2) (Prod.ext hs.symm rfl)
  · intro hk
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hq
    have hs' := (Finset.mem_filter.mp hs).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨s,Finset.mem_univ _,?_⟩,rfl⟩
    rw [slotKeyAt_eq_translatedKey]
    exact congrArg (translatedKey i.2) (Prod.ext hs' rfl)

private theorem fullHighLaurentCoefficientCode_eq_matching
    (p : DetuningRegime) (i : DetuningRow) (q : RelativeLaurentKey) :
    p.fullHighLaurentCoefficientCode (translatedKey i.2 (i.1,q)) =
      ∑ s ∈ matchingSlots i.1 q, p.highLaurentSlotCoefficient s (slotLayerAt i s) := by
  unfold fullHighLaurentCoefficientCode matchingSlots
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s _
  have he : slotKeyAt i s = translatedKey i.2 (i.1,q) ↔ relativeSlotKey s = (i.1,q) := by
    rw [slotKeyAt_eq_translatedKey]
    exact (translatedKey_injective i.2).eq_iff
  change (if slotKeyAt i s = translatedKey i.2 (i.1,q) then
    p.highLaurentSlotCoefficient s (slotLayerAt i s) else 0) = _
  simp only [he]

def rowLaurentGroupResponse (p : DetuningRegime) (x : DetuningRow → ℕ)
    (i : DetuningRow) (g : RelativeLaurentGroup) : ℕ :=
  let z := (g.2.map (fun s => p.highLaurentSlotCoefficient s (slotLayerAt i s))).sum
  sharpenedRoundedModulus z*x (g.1.1,i.2+g.1.2.1)

def highRowResponseFast (p : DetuningRegime) (x : DetuningRow → ℕ) (i : DetuningRow) : ℕ :=
  if hi : -5 ≤ i.1 ∧ i.1 ≤ 4 then
    let a : Fin 10 := ⟨(i.1+5).toNat,by omega⟩
    ((rowLaurentGroups a).map (rowLaurentGroupResponse p x i)).sum
  else 0

theorem highRowResponseFast_eq (p : DetuningRegime) (x : DetuningRow → ℕ) (i : DetuningRow) :
    p.highRowResponseFast x i = p.highRowResponseNat x i := by
  unfold highRowResponseFast
  split
  · rename_i hi
    let a : Fin 10 := ⟨(i.1+5).toNat,by omega⟩
    have ha : (a.val : ℤ)-5 = i.1 := by dsimp [a]; omega
    have hKeys := rowLaurentGroups_keys a
    rw [ha] at hKeys
    let f (q : RelativeLaurentKey) :=
      sharpenedRoundedModulus (p.fullHighLaurentCoefficientCode (translatedKey i.2 (i.1,q)))*
        x (q.1,i.2+q.2.1)
    change ((rowLaurentGroups a).map (rowLaurentGroupResponse p x i)).sum = _
    have hMap : (rowLaurentGroups a).map (rowLaurentGroupResponse p x i) =
        ((rowLaurentGroups a).map Prod.fst).map f := by
      rw [List.map_map]
      apply List.map_congr_left
      intro g hg
      have checked := List.all_eq_true.mp (rowLaurentGroups_slots a) g hg
      simp only [Bool.and_eq_true] at checked
      have hNd : g.2.Nodup := @of_decide_eq_true _ (List.nodupDecidable g.2) checked.1
      have hSlots : g.2.toFinset = matchingSlots i.1 g.1 := by
        rw [← ha]
        exact of_decide_eq_true checked.2
      unfold rowLaurentGroupResponse
      dsimp [f]
      rw [← List.sum_toFinset _ hNd, hSlots, p.fullHighLaurentCoefficientCode_eq_matching]
    rw [hMap, ← List.sum_toFinset _ hKeys.1, hKeys.2]
    unfold highRowResponseNat
    rw [highRowKeys_eq_image_relativeKeys]
    have hInj : Set.InjOn (fun q : RelativeLaurentKey => translatedKey i.2 (i.1,q))
        (rowRelativeKeys i.1 : Set RelativeLaurentKey) := by
      intro a _ b _ h
      have hPair : (i.1,a) = (i.1,b) := translatedKey_injective i.2 h
      exact congrArg Prod.snd hPair
    exact (Finset.sum_image (f := fun k : HorizontalLaurentKey =>
      sharpenedRoundedModulus (p.fullHighLaurentCoefficientCode k)*x k.2.1) hInj).symm
  · rename_i hi
    unfold highRowResponseNat
    have hEmpty : highRowKeys i = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro k hk
      obtain ⟨hk,hk'⟩ := Finset.mem_filter.mp hk
      obtain ⟨s,_,hSlot⟩ := Finset.mem_image.mp hk
      have hs := (highLaurentSlotKey_support s (slotLayerAt i s)).1
      change (-5 ≤ (slotKeyAt i s).1.1 ∧ (slotKeyAt i s).1.1 ≤ 4) at hs
      rw [hSlot,hk'] at hs
      exact hi hs
    rw [hEmpty,Finset.sum_empty]

end PeriodicAcoustic.Class65.DetuningRegime
