import PeriodicAcoustic.Class62IntegerTableChecker
import PeriodicAcoustic.Class62LowForceTable

/-! The sharpened row check with both fixed finite tables instantiated. -/

namespace PeriodicAcoustic.Class62

def checkCachedSharpenedRow (x : Array ℕ) (i : ℕ) : Bool :=
  decide (10*(localCachedLowRowResponse x i + localTableHighRowResponse sharpenedGrid x i) ≤
    989344*signedWeightMilli (sharpenedGrid.row i).1*x.getD i 0)

theorem checkCachedSharpenedRow_eq (x : Array ℕ) (i : ℕ) :
    checkCachedSharpenedRow x i = checkLocalSharpenedRow x i := by
  rw [← checkTableSharpenedRow_eq]
  unfold checkCachedSharpenedRow checkTableSharpenedRow
  exact congrArg (fun a : ℕ => decide
    (10*(a+localTableHighRowResponse sharpenedGrid x i) ≤
      989344*signedWeightMilli (sharpenedGrid.row i).1*x.getD i 0))
    (localCachedLowRowResponse_eq x i)

end PeriodicAcoustic.Class62

