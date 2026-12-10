import PeriodicAcoustic.Class63SparseSchurStepCertificate208
import PeriodicAcoustic.Class63PresetFirstPivot
import PeriodicAcoustic.Class63PresetExactLookup208

/-! Exact 208-bit arithmetic for the first actual lower-panel fill entry
between preset rows 166 and 137 after eliminating preset row 0. -/

namespace PeriodicAcoustic.Class63

open Class52 Class52.IntervalReplay Dyadic208

private def panelOneRecordedOld : ℕ → ℕ → DyadicComplexRect
  | 0, 0 => ⟨⟨-284329219136194308025625307003782115125200206372175449662053378,-284329219136194308025625307003782115125200206372175449662053377⟩,⟨0,0⟩⟩
  | 1, 0 => ⟨⟨-12222322796334051409196774362045618839482308143756884012978825,-12222322796334051409196774362045618839482308143756884012978824⟩,⟨-24444645592668102818393548724091237678964616287513768025957649,-24444645592668102818393548724091237678964616287513768025957648⟩⟩
  | 1, 1 => ⟨⟨-1078341394634042765222121342297308431437723174687774271316178221,-1078341394634042765222121342297308431437723174687774271316178220⟩,⟨0,0⟩⟩
  | 2, 0 => ⟨⟨0,0⟩,⟨10284403483257537763468557390983440656142099160209874145928806,10284403483257537763468557390983440656142099160209874145928807⟩⟩
  | 2, 1 => ⟨⟨0,0⟩,⟨0,0⟩⟩
  | 2, 2 => ⟨⟨-313069964592915502082677772030447022970184099002813798860060335,-313069964592915502082677772030447022970184099002813798860060334⟩,⟨0,0⟩⟩
  | _, _ => zeroRect

private def panelOneRecordedNext : ℕ → ℕ → DyadicComplexRect
  | 1, 1 => ⟨⟨-1075714419204088251722985679930882770713784938185144760054565279,-1075714419204088251722985679930882770713784938185144760054565276⟩,⟨0,0⟩⟩
  | 2, 1 => ⟨⟨-884181369202900618861359515481415477570420574825380242527183,-884181369202900618861359515481415477570420574825380242527181⟩,⟨-442090684601450309430679757740707738785210287412690121263592,-442090684601450309430679757740707738785210287412690121263590⟩⟩
  | 2, 2 => ⟨⟨-312697969919530294286987278545126741419181159106340954425213735,-312697969919530294286987278545126741419181159106340954425213733⟩,⟨0,0⟩⟩
  | _, _ => zeroRect


private def panelOnePresetIndex : ℕ → Fin (windowRow 0).liftSize
  | 0 => ⟨0,by decide⟩
  | 1 => ⟨137,by decide⟩
  | _ => ⟨166,by decide⟩

private def panelOneLabel0 : FiniteLiftIndex (windowRow 0) :=
  ((false,1),⟨![(-1 : ℤ),3],(mem_transverseDisk_iff 0 _).mpr (by
    norm_num [transverseEnergyQ,windowRow])⟩)

private def panelOneLabel1 : FiniteLiftIndex (windowRow 0) :=
  ((false,0),⟨![(1 : ℤ),3],(mem_transverseDisk_iff 0 _).mpr (by
    norm_num [transverseEnergyQ,windowRow])⟩)

private def panelOneLabel2 : FiniteLiftIndex (windowRow 0) :=
  ((true,2),⟨![(-1 : ℤ),4],(mem_transverseDisk_iff 0 _).mpr (by
    norm_num [transverseEnergyQ,windowRow])⟩)

private theorem panelOnePresetLabel_of_rank (a : Fin (windowRow 0).liftSize)
    (I : FiniteLiftIndex (windowRow 0))
    (hRank : liftSourceRank (windowRow 0) I = (presetPivotOrdinal 0 a).val) :
    presetLiftLabel 0 a = I := by
  let E := liftSourceEnumeration 0
  have he : presetPivotOrdinal 0 a = E.symm I :=
    Fin.ext (hRank.symm.trans (liftSourceRank_eq 0 I))
  change E (presetPivotOrdinal 0 a) = I
  rw [he,Equiv.apply_symm_apply]

set_option maxRecDepth 4300 in
set_option maxHeartbeats 1500000 in
private theorem panelOnePresetLabel0 :
    presetLiftLabel 0 (panelOnePresetIndex 0) = panelOneLabel0 := by
  exact panelZeroPresetFirstLabel

set_option maxRecDepth 4300 in
set_option maxHeartbeats 1500000 in
private theorem panelOnePresetLabel1 :
    presetLiftLabel 0 (panelOnePresetIndex 1) = panelOneLabel1 := by
  apply panelOnePresetLabel_of_rank
  calc
    _ = 275 := by
      unfold liftSourceRank
      decide +kernel
    _ = _ := by
      unfold panelOnePresetIndex
      decide +kernel

set_option maxRecDepth 4300 in
set_option maxHeartbeats 1500000 in
private theorem panelOnePresetLabel2 :
    presetLiftLabel 0 (panelOnePresetIndex 2) = panelOneLabel2 := by
  apply panelOnePresetLabel_of_rank
  calc
    _ = 115 := by
      unfold liftSourceRank
      decide +kernel
    _ = _ := by
      unfold panelOnePresetIndex
      decide +kernel

private def panelOneSourceOld (i j : ℕ) : DyadicComplexRect :=
  let z := sparseFiniteComparisonEntry (windowRow 0) false
    (presetLiftLabel 0 (panelOnePresetIndex i)) (presetLiftLabel 0 (panelOnePresetIndex j))
  encloseComplex (z.re,z.im)

set_option maxRecDepth 4300 in
set_option maxHeartbeats 1500000 in
private theorem panelOneOld00 :
    panelOneSourceOld 0 0 = panelOneRecordedOld 0 0 := by
  rw [panelOneSourceOld,panelOnePresetLabel0]
  have hRe : (sparseFiniteComparisonEntry (windowRow 0) false panelOneLabel0 panelOneLabel0).re =
      (-74093/107200:ℚ) := by
    decide +kernel
  have hIm : (sparseFiniteComparisonEntry (windowRow 0) false panelOneLabel0 panelOneLabel0).im =
      (0:ℚ) := by
    decide +kernel
  rw [hRe,hIm]
  decide +kernel

set_option maxRecDepth 4300 in
set_option maxHeartbeats 1500000 in
private theorem panelOneOld10 :
    panelOneSourceOld 1 0 = panelOneRecordedOld 1 0 := by
  rw [panelOneSourceOld,panelOnePresetLabel1,panelOnePresetLabel0]
  have hRe : (sparseFiniteComparisonEntry (windowRow 0) false panelOneLabel1 panelOneLabel0).re =
      (-637/21440:ℚ) := by
    decide +kernel
  have hIm : (sparseFiniteComparisonEntry (windowRow 0) false panelOneLabel1 panelOneLabel0).im =
      (-637/10720:ℚ) := by
    decide +kernel
  rw [hRe,hIm]
  decide +kernel

set_option maxRecDepth 4300 in
set_option maxHeartbeats 1500000 in
private theorem panelOneOld11 :
    panelOneSourceOld 1 1 = panelOneRecordedOld 1 1 := by
  rw [panelOneSourceOld,panelOnePresetLabel1]
  have hRe : (sparseFiniteComparisonEntry (windowRow 0) false panelOneLabel1 panelOneLabel1).re =
      (-1066736622067/406949038080:ℚ) := by
    decide +kernel
  have hIm : (sparseFiniteComparisonEntry (windowRow 0) false panelOneLabel1 panelOneLabel1).im =
      (0:ℚ) := by
    decide +kernel
  rw [hRe,hIm]
  decide +kernel

set_option maxRecDepth 4300 in
set_option maxHeartbeats 1500000 in
private theorem panelOneOld20 :
    panelOneSourceOld 2 0 = panelOneRecordedOld 2 0 := by
  rw [panelOneSourceOld,panelOnePresetLabel2,panelOnePresetLabel0]
  have hRe : (sparseFiniteComparisonEntry (windowRow 0) false panelOneLabel2 panelOneLabel0).re =
      (0:ℚ) := by
    decide +kernel
  have hIm : (sparseFiniteComparisonEntry (windowRow 0) false panelOneLabel2 panelOneLabel0).im =
      (1/40:ℚ) := by
    decide +kernel
  rw [hRe,hIm]
  decide +kernel

set_option maxRecDepth 4300 in
set_option maxHeartbeats 1500000 in
private theorem panelOneOld21 :
    panelOneSourceOld 2 1 = panelOneRecordedOld 2 1 := by
  rw [panelOneSourceOld,panelOnePresetLabel2,panelOnePresetLabel1]
  have hRe : (sparseFiniteComparisonEntry (windowRow 0) false panelOneLabel2 panelOneLabel1).re =
      (0:ℚ) := by
    decide +kernel
  have hIm : (sparseFiniteComparisonEntry (windowRow 0) false panelOneLabel2 panelOneLabel1).im =
      (0:ℚ) := by
    decide +kernel
  rw [hRe,hIm]
  decide +kernel

set_option maxRecDepth 4300 in
set_option maxHeartbeats 1500000 in
private theorem panelOneOld22 :
    panelOneSourceOld 2 2 = panelOneRecordedOld 2 2 := by
  rw [panelOneSourceOld,panelOnePresetLabel2]
  have hRe : (sparseFiniteComparisonEntry (windowRow 0) false panelOneLabel2 panelOneLabel2).re =
      (-19852615617/26086476800:ℚ) := by
    decide +kernel
  have hIm : (sparseFiniteComparisonEntry (windowRow 0) false panelOneLabel2 panelOneLabel2).im =
      (0:ℚ) := by
    decide +kernel
  rw [hRe,hIm]
  decide +kernel

set_option maxRecDepth 4300 in
set_option maxHeartbeats 1500000 in
theorem panelOneRecordedFirstSparsePivot :
    checkSparseSchurStep208 3 0 panelOneRecordedOld panelOneRecordedNext
      (panelOneRecordedOld 0 0).re [(1,1),(2,2)] [(1,1),(2,1),(2,2)] [1,2] = true := by
  decide +kernel

set_option maxRecDepth 4300 in
set_option maxHeartbeats 1500000 in
theorem panelOneActualSourceFirstFill :
    sparseSchurEntry208 panelOneSourceOld 0 2 1 = panelOneRecordedNext 2 1 := by
  unfold sparseSchurEntry208
  rw [panelOneOld21,panelOneOld20,panelOneOld10,panelOneOld00]
  decide +kernel

theorem panelOneActualSourceFirstFill_nonzero :
    panelOneSourceOld 2 1 = zeroRect ∧ sparseSchurEntry208 panelOneSourceOld 0 2 1 ≠ zeroRect := by
  rw [panelOneOld21,panelOneActualSourceFirstFill]
  decide +kernel

private theorem panelOneInitializedLookup (i j : ℕ)
    (h : (panelOnePresetIndex j).val ≤ (panelOnePresetIndex i).val) :
    lookup (presetInitial208 0 false) (panelOnePresetIndex i).val (panelOnePresetIndex j).val =
      panelOneSourceOld i j :=
  presetInitial208_lookup_exact 0 false (panelOnePresetIndex i) (panelOnePresetIndex j) h

theorem panelOneInitializedFirstFill :
    lookup (step208 (windowRow 0).liftSize 0 (presetInitial208 0 false)) 166 137 =
      panelOneRecordedNext 2 1 := by
  rw [lookup_step208_eq_sparseSchurEntry _ _ _ (by decide) (by decide) (by decide)]
  unfold sparseSchurEntry208
  have h21 : lookup (presetInitial208 0 false) 166 137 = panelOneRecordedOld 2 1 :=
    (panelOneInitializedLookup 2 1 (by decide)).trans panelOneOld21
  have h20 : lookup (presetInitial208 0 false) 166 0 = panelOneRecordedOld 2 0 :=
    (panelOneInitializedLookup 2 0 (by decide)).trans panelOneOld20
  have h10 : lookup (presetInitial208 0 false) 137 0 = panelOneRecordedOld 1 0 :=
    (panelOneInitializedLookup 1 0 (by decide)).trans panelOneOld10
  have h00 : lookup (presetInitial208 0 false) 0 0 = panelOneRecordedOld 0 0 :=
    (panelOneInitializedLookup 0 0 (by decide)).trans panelOneOld00
  rw [h21,h20,h10,h00]
  decide +kernel



end PeriodicAcoustic.Class63
