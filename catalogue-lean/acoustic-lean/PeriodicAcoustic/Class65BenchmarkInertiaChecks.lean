import PeriodicAcoustic.Class65BenchmarkLiteralChecks
import PeriodicAcoustic.Class65MiddleInertiaReduction

/-! The full fixed-tensor benchmark reduces to its finite arithmetic certificates. -/

noncomputable section

namespace PeriodicAcoustic.Class49

theorem noFlatOn_univ_of_literalArithmetic
    (hEarlier : Class58.EarlierWindowChecks) (h58 : Class58.WindowChecks)
    (h61 : ∀ i : Fin 9, Class61.cachedEndpointAccepted (Class61.windowRow i) false = true ∧
      Class61.cachedEndpointAccepted (Class61.windowRow i) true = true)
    (h63 : ∀ i : Fin 7, Class63.cachedReplay208_checks i false = true)
    (h65 : Class65.MiddleInertiaRowsHavePositiveCount) :
    NoFlatOn tensor.field Set.univ :=
  noFlatOn_univ_of_all_literalWindowChecks hEarlier h58 h61 h63
    (Class65.middleInertiaRowsExclude_of_positiveCount h65)

end PeriodicAcoustic.Class49
