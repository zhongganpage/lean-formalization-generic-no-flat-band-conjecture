import PeriodicAcoustic.Class55CachedGaussianEntries
import PeriodicAcoustic.Class61FastEndpointReplay

/-! Literal Class 61 replay with hash-based symbolic fill and cached
membership for evaluating the dominant-extended lower entries. -/

namespace PeriodicAcoustic.Class61

open Class52 Class52.SparseReplay

def cachedSourceEndpoint (r : WideWindowRow) (lower : Bool) : Endpoint :=
  let F := coreIndices r
  if lower then
    let G := lowerIndices r
    ⟨G, r.gamma1, r.gamma2, cachedGaussianHybridEntry r.gamma1 r.gamma2 r.upper F G⟩
  else
    ⟨F, r.gamma1, r.gamma2, scaledGaussianMatrixEntry r.gamma1 r.gamma2 r.lower F false⟩

theorem cachedSourceEndpoint_eq (r : WideWindowRow) (lower : Bool) :
    cachedSourceEndpoint r lower = sourceEndpoint r lower := by
  cases lower
  · rfl
  · simp only [cachedSourceEndpoint, sourceEndpoint, ↓reduceIte,
      cachedGaussianHybridEntry_eq]

def cachedEndpointReport (r : WideWindowRow) (lower : Bool) : Except ℕ IntervalReplay.PanelReport :=
  (cachedSourceEndpoint r lower).fastRunReport

theorem cachedEndpointReport_eq (r : WideWindowRow) (lower : Bool) :
    cachedEndpointReport r lower = endpointReport r lower := by
  rw [cachedEndpointReport, cachedSourceEndpoint_eq, Endpoint.fastRunReport_eq]
  rfl

def cachedEndpointAccepted (r : WideWindowRow) (lower : Bool) : Bool :=
  (cachedSourceEndpoint r lower).fastAccepts (if lower then r.lowerSize else r.upperSize)
    r.negativeCount (if lower then r.lowerPivotThousandth else r.upperPivotThousandth)

theorem cachedEndpointAccepted_eq (r : WideWindowRow) (lower : Bool) :
    cachedEndpointAccepted r lower = endpointAccepted r lower := by
  rw [cachedEndpointAccepted, cachedSourceEndpoint_eq, Endpoint.fastAccepts_eq]
  rfl

theorem endpointInertia_of_cachedReplay (r : WideWindowRow)
    (hu : cachedEndpointAccepted r false = true) (hl : cachedEndpointAccepted r true = true) :
    EndpointInertia r :=
  endpointInertia_of_replay r ((cachedEndpointAccepted_eq r false) ▸ hu)
    ((cachedEndpointAccepted_eq r true) ▸ hl)

theorem noFlatOn_Class61_of_cachedReplay
    (h58 : NoFlatOn Class49.tensor.field (Set.Icc 0 (((2614 : ℝ) / 100) * Real.pi^2)))
    (h : ∀ i : Fin 9, cachedEndpointAccepted (windowRow i) false = true ∧
      cachedEndpointAccepted (windowRow i) true = true) :
    NoFlatOn Class49.tensor.field (Set.Icc 0 (((2943 : ℝ) / 100) * Real.pi^2)) :=
  noFlatOn_Class61_of_endpointInertia h58
    (fun i => endpointInertia_of_cachedReplay (windowRow i) (h i).1 (h i).2)

end PeriodicAcoustic.Class61
