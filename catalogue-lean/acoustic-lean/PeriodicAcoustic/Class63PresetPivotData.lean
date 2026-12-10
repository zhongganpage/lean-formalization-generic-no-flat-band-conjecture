import PeriodicAcoustic.Class63PresetOrdinalArrays
import PeriodicAcoustic.Class63PivotOrdinalCheck

/-! The source lift replay uses the precomputed order after a kernel-checked
single-pass permutation check. -/

namespace PeriodicAcoustic.Class63

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
private theorem presetPivotOrdinals_checked (i : Fin 7) :
    let n := (windowRow i).liftSize
    let a := presetPivotOrdinals i
    a.size = n ∧ pivotOrderBitsCheck n a.toList 0 = true := by
  fin_cases i <;> decide +kernel

private theorem presetPivotOrdinals_wellFormed (i : Fin 7) :
    let n := (windowRow i).liftSize
    let a := presetPivotOrdinals i
    a.size = n ∧ a.toList.Nodup ∧ ∀ j ∈ a.toList, j < n := by
  intro n a
  have h : a.size = n ∧ pivotOrderBitsCheck n a.toList 0 = true :=
    presetPivotOrdinals_checked i
  obtain ⟨hN,hBound⟩ := pivotOrderBitsCheck_sound n a.toList 0 h.2
  exact ⟨h.1,hN,fun j hj => (hBound j hj).1⟩

def presetPivotOrdinal (i : Fin 7) (a : Fin (windowRow i).liftSize) : Fin (windowRow i).liftSize :=
  let h : a.val < (presetPivotOrdinals i).size := (presetPivotOrdinals_wellFormed i).1.symm ▸ a.isLt
  ⟨(presetPivotOrdinals i)[a.val]'h,
    (presetPivotOrdinals_wellFormed i).2.2 _ (Array.getElem_mem_toList h)⟩

theorem presetPivotOrdinal_injective (i : Fin 7) : Function.Injective (presetPivotOrdinal i) := by
  let a := presetPivotOrdinals i
  let n := (windowRow i).liftSize
  have hSize : a.toList.length = n := (presetPivotOrdinals_wellFormed i).1
  intro x y h
  let u := x.cast hSize.symm
  let v := y.cast hSize.symm
  have ht : a.toList.get u = a.toList.get v := by
    have hv := congrArg (fun f : Fin n => f.val) h
    simpa only [List.get_eq_getElem,Array.getElem_toList,Fin.val_cast,u,v,presetPivotOrdinal] using hv
  have he := ((presetPivotOrdinals_wellFormed i).2.1).injective_get ht
  exact Fin.ext (congrArg (fun t : Fin a.toList.length => t.val) he)

def liftSourceLabelAt (i : Fin 7) (a : Fin (windowRow i).liftSize) : FiniteLiftIndex (windowRow i) :=
  (liftSourceLabels (windowRow i)).get (a.cast (liftSourceLabels_size i).symm)

theorem liftSourceLabelAt_bijective (i : Fin 7) : Function.Bijective (liftSourceLabelAt i) := by
  constructor
  · intro a b h
    have he := (liftSourceLabels_nodup (windowRow i)).injective_get h
    exact Fin.ext (congrArg (fun j : Fin (liftSourceLabels (windowRow i)).length => j.val) he)
  · intro I
    obtain ⟨a,ha⟩ := List.mem_iff_get.mp (mem_liftSourceLabels (windowRow i) I)
    refine ⟨a.cast (liftSourceLabels_size i),?_⟩
    simpa only [liftSourceLabelAt,Fin.cast_cast,Fin.cast_eq_self] using ha

def presetLiftLabel (i : Fin 7) (a : Fin (windowRow i).liftSize) : FiniteLiftIndex (windowRow i) :=
  liftSourceLabelAt i (presetPivotOrdinal i a)

noncomputable def presetLiftEquiv (i : Fin 7) : Fin (windowRow i).liftSize ≃ FiniteLiftIndex (windowRow i) :=
  Equiv.ofBijective (presetLiftLabel i) ((liftSourceLabelAt_bijective i).comp
    ⟨presetPivotOrdinal_injective i,Finite.injective_iff_surjective.mp (presetPivotOrdinal_injective i)⟩)

end PeriodicAcoustic.Class63
