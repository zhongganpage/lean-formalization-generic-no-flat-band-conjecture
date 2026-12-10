import PeriodicAcoustic.Class54SparseHashOrder
import PeriodicAcoustic.Class54SparseOrderedReplay

/-! Ordered interval replay with hash-based symbolic fill. Its complete
result, including the order-sensitive interval pivot margins, equals
the specification. -/

open UnitAddTorus

namespace PeriodicAcoustic.Class52.SparseReplay

open IntervalReplay

/-- Construct the sparse triangle in the supplied list order. -/
private def Endpoint.initialTriangleIn (p : Endpoint) (labels : List Index) : LowerTriangle :=
  let a := labels.toArray
  let label (i : ℕ) := (a[i]?).getD 0
  let keys := Std.HashMap.ofList ((List.range a.size).map fun i => (labelKey (label i), i))
  let offsets := class52StencilDifferences.sort (class52PivotLE 0 0)
  initializeLowerCandidates p.support.card
    (fun i => i :: offsets.filterMap (fun d => keys[labelKey (label i + d)]?))
    (fun i j => encloseGaussian (p.scaledEntry (label i) (label j)))

private theorem Endpoint.initialTriangleIn_pivotLabels (p : Endpoint) :
    p.initialTriangleIn p.pivotLabels = p.initialTriangle := rfl

def Endpoint.fastPivotLabels (p : Endpoint) : List Index :=
  fastMinimumDegreeLabels p.gamma1 p.gamma2 p.support p.scaledEntry

theorem Endpoint.fastPivotLabels_eq (p : Endpoint) :
    p.fastPivotLabels = p.pivotLabels :=
  fastMinimumDegreeLabels_eq p.gamma1 p.gamma2 p.support p.scaledEntry

def Endpoint.fastRun (p : Endpoint) : Except ℕ (List DyadicInterval) :=
  replay p.support.card (p.initialTriangleIn p.fastPivotLabels)

theorem Endpoint.fastRun_eq (p : Endpoint) : p.fastRun = p.run := by
  rw [Endpoint.fastRun, p.fastPivotLabels_eq, p.initialTriangleIn_pivotLabels]
  rfl

def Endpoint.fastRunReport (p : Endpoint) : Except ℕ PanelReport :=
  p.fastRun.map panelReport

theorem Endpoint.fastRunReport_eq (p : Endpoint) : p.fastRunReport = p.runReport := by
  rw [Endpoint.fastRunReport, p.fastRun_eq]
  rfl

def Endpoint.fastAccepts (p : Endpoint) (size count marginMilli : ℕ) : Bool :=
  match p.fastRunReport with
  | .error _ => false
  | .ok r => r.size == size && r.negatives == count &&
      r.minAbsTicks.elim false (fun t =>
        decide ((50 : ℤ) * marginMilli * DyadicInterval.scale < 1000 * t))

theorem Endpoint.fastAccepts_eq (p : Endpoint) (size count marginMilli : ℕ) :
    p.fastAccepts size count marginMilli = p.accepts size count marginMilli := by
  rw [Endpoint.fastAccepts, p.fastRunReport_eq]
  rfl

end PeriodicAcoustic.Class52.SparseReplay
