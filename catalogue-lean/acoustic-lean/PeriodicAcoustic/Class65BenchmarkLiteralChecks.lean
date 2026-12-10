import PeriodicAcoustic.Class65BenchmarkAssembly
import PeriodicAcoustic.Class58WindowAssembly

/-! Exact arithmetic obligations for the full Class 49 benchmark. -/

noncomputable section

namespace PeriodicAcoustic.Class49

theorem noFlatOn_univ_of_all_literalWindowChecks
    (hEarlier : Class58.EarlierWindowChecks) (h58 : Class58.WindowChecks)
    (h61 : ∀ i : Fin 9, Class61.cachedEndpointAccepted (Class61.windowRow i) false = true ∧
      Class61.cachedEndpointAccepted (Class61.windowRow i) true = true)
    (h63 : ∀ i : Fin 7, Class63.cachedReplay208_checks i false = true)
    (h65 : Class65.MiddleInertiaRowsExclude) :
    NoFlatOn tensor.field Set.univ :=
  noFlatOn_univ_of_literalWindowChecks (Class58.noFlatOn_throughClass58_of_literalChecks hEarlier h58)
    h61 h63 h65

end PeriodicAcoustic.Class49
