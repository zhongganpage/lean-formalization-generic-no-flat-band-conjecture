import PeriodicAcoustic.Class62RowLocalArithmetic
import PeriodicAcoustic.Class62RoundedPhysicalEdges

/-! Pure row-local arithmetic for the separately rounded low placements
and the combined sharpened high coefficients. -/

namespace PeriodicAcoustic.Class62

def localForceData (g : DetuningGrid) (p : DetuningRow) : List (DetuningRow × ℕ) :=
  (List.finRange 5).flatMap fun a =>
    (List.finRange 3).filterMap fun b =>
      let k := (a,b)
      let q := forceInput p k
      let value := forceInputGrid p k
      if value ≠ 0 && g.contains q then some (q,value) else none

def localLowCrossingResponse (g : DetuningGrid) (x : Array ℕ) (p : DetuningRow) (n r : ℤ) : ℕ :=
  if r.natAbs ≤ g.strip ∧ (r-1).natAbs ≤ g.strip then
    let U := localForceData g (n,r)
    let V := localForceData g (n-2,r-1)
    ((U.filter (fun a => decide (a.1 = p))).flatMap fun a =>
      V.map (fun b => lowStripPlacement g n r a.2 b.2 * x.getD (g.index b.1) 0)).sum +
    ((V.filter (fun b => decide (b.1 = p))).flatMap fun b =>
      U.map (fun a => lowStripPlacement g n r a.2 b.2 * x.getD (g.index a.1) 0)).sum
  else 0

def localLowRowResponse (g : DetuningGrid) (x : Array ℕ) (i : ℕ) : ℕ :=
  let p := g.row i
  if p.2.natAbs ≤ g.strip+1 then
    ((List.finRange 4).flatMap fun n =>
      [p.2-1,p.2,p.2+1,p.2+2].map (localLowCrossingResponse g x p (highLaurentTop n))).sum
  else 0

def localSharpenedRowResponse (g : DetuningGrid) (x : Array ℕ) (i : ℕ) : ℕ :=
  localLowRowResponse g x i + localHighRowResponse g x i

/-- Literal strict-ratio check against one row of the pure local evaluator. -/
def checkLocalSharpenedRow (x : Array ℕ) (i : ℕ) : Bool :=
  decide (10*localSharpenedRowResponse sharpenedGrid x i ≤
    989344*signedWeightMilli (sharpenedGrid.row i).1*x.getD i 0)

end PeriodicAcoustic.Class62

