import PeriodicAcoustic.Class63LiteralSectionSchur

/-! The literal core Schur inequality expressed through a correction map. -/

noncomputable section

open scoped InnerProductSpace

namespace PeriodicAcoustic.Class63

open Class59

set_option maxRecDepth 2400 in
set_option maxHeartbeats 600000 in
theorem literalLowerComparison_le_sectionSchur_of_correction (i : Fin 7)
    (S : Finset TransverseIndex) (e : ℝ)
    (he : e ∈ Set.Icc ((windowRow i).lower : ℝ) ((windowRow i).upper : ℝ))
    (V : FiniteLiftRows (finiteExteriorLabels i S) ≃L[ℂ] FiniteLiftRows (finiteExteriorLabels i S))
    (hVnorm : ‖V.symm.toContinuousLinearMap‖ ≤ ((windowRow i).exteriorInverseBound : ℝ))
    (Q : FiniteLiftRows (transverseDisk (windowRow i)) →L[ℂ] FiniteLiftRows (finiteExteriorLabels i S))
    (hQ : ∀ v, Q v = V.symm
      ((finiteLiftCrossPotential (transverseDisk (windowRow i)) (finiteExteriorLabels i S)).adjoint v))
    (u : FiniteLiftRows (transverseDisk (windowRow i))) :
    (inner ℂ u (literalLiftComparisonOperator (windowRow i) false u)).re ≤
      (inner ℂ u (finiteLiftOperator (transverseDisk (windowRow i)) (windowRow i) e u -
        finiteLiftCrossPotential (transverseDisk (windowRow i)) (finiteExteriorLabels i S) (Q u))).re := by
  rw [hQ]
  exact literalLowerComparison_le_sectionSchur i S e he V hVnorm u

end PeriodicAcoustic.Class63
