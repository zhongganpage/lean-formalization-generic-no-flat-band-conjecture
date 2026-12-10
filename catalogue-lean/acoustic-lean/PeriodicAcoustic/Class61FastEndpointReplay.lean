import PeriodicAcoustic.Class61EndpointReplay
import PeriodicAcoustic.Class54SparseHashReplay

/-! The literal Class 61 endpoint replay with proved-equal hash-based
symbolic fill. -/

namespace PeriodicAcoustic.Class61

open Class52 Class52.SparseReplay

def fastEndpointReport (r : WideWindowRow) (lower : Bool) : Except ℕ IntervalReplay.PanelReport :=
  (sourceEndpoint r lower).fastRunReport

theorem fastEndpointReport_eq (r : WideWindowRow) (lower : Bool) :
    fastEndpointReport r lower = endpointReport r lower :=
  (sourceEndpoint r lower).fastRunReport_eq

def fastEndpointAccepted (r : WideWindowRow) (lower : Bool) : Bool :=
  (sourceEndpoint r lower).fastAccepts (if lower then r.lowerSize else r.upperSize)
    r.negativeCount (if lower then r.lowerPivotThousandth else r.upperPivotThousandth)

theorem fastEndpointAccepted_eq (r : WideWindowRow) (lower : Bool) :
    fastEndpointAccepted r lower = endpointAccepted r lower :=
  (sourceEndpoint r lower).fastAccepts_eq _ _ _

theorem endpointInertia_of_fastReplay (r : WideWindowRow)
    (hu : fastEndpointAccepted r false = true) (hl : fastEndpointAccepted r true = true) :
    EndpointInertia r :=
  endpointInertia_of_replay r ((fastEndpointAccepted_eq r false) ▸ hu)
    ((fastEndpointAccepted_eq r true) ▸ hl)

theorem noFlatOn_Class61_of_fastReplay
    (h58 : NoFlatOn Class49.tensor.field (Set.Icc 0 (((2614 : ℝ) / 100) * Real.pi^2)))
    (h : ∀ i : Fin 9, fastEndpointAccepted (windowRow i) false = true ∧
      fastEndpointAccepted (windowRow i) true = true) :
    NoFlatOn Class49.tensor.field (Set.Icc 0 (((2943 : ℝ) / 100) * Real.pi^2)) :=
  noFlatOn_Class61_of_endpointInertia h58
    (fun i => endpointInertia_of_fastReplay (windowRow i) (h i).1 (h i).2)

end PeriodicAcoustic.Class61
