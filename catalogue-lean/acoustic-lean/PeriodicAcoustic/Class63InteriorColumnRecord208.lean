import PeriodicAcoustic.Class63InteriorPivotColumn208

/-! Check an interior pivot column in source-order blocks. The validated
preset permutation selects the corresponding value for each lower key. -/

namespace PeriodicAcoustic.Class63

open Class52 Class52.IntervalReplay

def checkInteriorColumnBlock208 (r : WindowRow) (upper : Bool) (pivot : FiniteLiftIndex r)
    (labels : List (FiniteLiftIndex r)) (values : List DyadicComplexRect) (block : ℕ) : Bool :=
  (((labels.zip values).drop (24*block)).take 24).all fun e =>
    decide (interiorFixedLiftColumn208 r upper pivot e.1 = e.2)

theorem presetInitial208_lookup_of_checkedInteriorColumn (i : Fin 7) (upper : Bool)
    {labels : List (FiniteLiftIndex (windowRow i))} {values : List DyadicComplexRect}
    {pivotLabel : FiniteLiftIndex (windowRow i)} (a b : Fin (windowRow i).liftSize) (hba : b.val ≤ a.val)
    (hLabels : checkLiftSourceLabels i labels = true) (hValues : values.length = (windowRow i).liftSize)
    (hPivot : presetLiftLabel i b = pivotLabel)
    (hExterior : prunedExteriorCoeffs liftCoefficientTable (windowRow i) (presetLiftLabel i b) = ∅)
    (hBlocks : ∀ j, 24*j < (windowRow i).liftSize →
      checkInteriorColumnBlock208 (windowRow i) upper pivotLabel labels values j = true) :
    lookup (presetInitial208 i upper) a.val b.val =
      (values[(presetPivotOrdinal i a).val]?).getD zeroRect := by
  let k := (presetPivotOrdinal i a).val
  let block := k/24
  let offset := k%24
  let value := (values[k]?).getD zeroRect
  have hk : k < (windowRow i).liftSize := (presetPivotOrdinal i a).isLt
  have hOffset : offset < 24 := Nat.mod_lt k (by decide)
  have hDecomp : 24*block+offset = k := by
    dsimp only [block,offset]
    omega
  have hBlock : 24*block < (windowRow i).liftSize := by omega
  have hValue : values[k]? = some value := by
    have hin : k < values.length := hValues.symm ▸ hk
    simp only [value,List.getElem?_eq_getElem hin,Option.getD_some]
  have hPair : (labels.zip values)[k]? = some (presetLiftLabel i a,value) := by
    apply List.getElem?_zip_eq_some.mpr
    exact ⟨checkedSourceLabels_presetLookup i hLabels a,hValue⟩
  have hMem : (presetLiftLabel i a,value) ∈ ((labels.zip values).drop (24*block)).take 24 := by
    apply List.mem_of_getElem? (i := offset)
    rw [List.getElem?_take_of_lt hOffset,List.getElem?_drop,hDecomp]
    exact hPair
  have hChecked := hBlocks block hBlock
  unfold checkInteriorColumnBlock208 at hChecked
  have hEntry : interiorFixedLiftColumn208 (windowRow i) upper pivotLabel (presetLiftLabel i a) = value :=
    of_decide_eq_true (List.all_eq_true.mp hChecked (presetLiftLabel i a,value) hMem)
  calc
    _ = interiorFixedLiftColumn208 (windowRow i) upper (presetLiftLabel i b) (presetLiftLabel i a) :=
      presetInitial208_lookup_of_emptyExterior i upper a b hba hExterior
    _ = interiorFixedLiftColumn208 (windowRow i) upper pivotLabel (presetLiftLabel i a) :=
      congrArg (fun I => interiorFixedLiftColumn208 (windowRow i) upper I (presetLiftLabel i a)) hPivot
    _ = _ := hEntry

end PeriodicAcoustic.Class63
