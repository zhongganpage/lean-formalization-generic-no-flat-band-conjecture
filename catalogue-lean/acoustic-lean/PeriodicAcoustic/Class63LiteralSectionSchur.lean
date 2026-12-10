import PeriodicAcoustic.Class63LiteralComparisonOperator
import PeriodicAcoustic.Class63LiteralComparisonDimension
import PeriodicAcoustic.Class63FiniteLiftPartitionBlocks
import PeriodicAcoustic.Class63FullBoundarySchur

/-! The exact lower matrix bounds the literal finite-section core Schur complement. -/

noncomputable section

open scoped InnerProductSpace

namespace PeriodicAcoustic.Class63

open Class59

set_option maxRecDepth 2400 in
set_option maxHeartbeats 650000 in
theorem literalLowerComparison_le_sectionSchur (i : Fin 7)
    (S : Finset TransverseIndex) (e : ℝ)
    (he : e ∈ Set.Icc ((windowRow i).lower : ℝ) ((windowRow i).upper : ℝ))
    (V : FiniteLiftRows (finiteExteriorLabels i S) ≃L[ℂ] FiniteLiftRows (finiteExteriorLabels i S))
    (hVnorm : ‖V.symm.toContinuousLinearMap‖ ≤ ((windowRow i).exteriorInverseBound : ℝ))
    (u : FiniteLiftRows (transverseDisk (windowRow i))) :
    let r := windowRow i
    let F := transverseDisk r
    let C := finiteLiftCrossPotential F (finiteExteriorLabels i S)
    (inner ℂ u (literalLiftComparisonOperator r false u)).re ≤
      (inner ℂ u (finiteLiftOperator F r e u-C (V.symm (C.adjoint u)))).re := by
  intro r F C
  let B := boundaryTransverseLabels F
  let E := finiteExteriorLabels i S
  let A := finiteLiftOperator F r e
  let A₀ := finiteLiftOperator F r (r.midpoint : ℝ)
  let C₀ := finiteLiftBoundary F B
  let P := finiteRowsTransfer (ι := LiftRow) B E
  have hC₀ : C₀.adjoint = finiteLiftCrossPotential B F :=
    finiteLiftCrossPotential_adjoint F B
  have hBoundary : C.adjoint = P.comp C₀.adjoint := by
    rw [hC₀]
    exact finiteLiftExterior_adjoint_through_boundary i S
  have hEnergy : ‖A-A₀‖ ≤ (r.radius : ℝ) :=
    (norm_finiteLiftOperator_energy_sub_le F r e (r.midpoint : ℝ)).trans
      (abs_sub_windowMidpoint_le_radius r he)
  have hLower := liftSchur_lower_with_full_boundaryGram A A₀ C V.symm.toContinuousLinearMap
    C₀.adjoint P (finiteRowsTransfer_norm_le B E) hBoundary hEnergy hVnorm u
  rw [ContinuousLinearMap.adjoint_adjoint] at hLower
  have hPair :
      (inner ℂ u ((A₀-(r.radius : ℝ) • (1 : FiniteLiftRows F →L[ℂ] FiniteLiftRows F)-
        (r.exteriorInverseBound : ℝ) • (C₀.comp C₀.adjoint)) u)).re =
        (inner ℂ u (literalLiftComparisonOperator r false u)).re := by
    dsimp only [A₀,C₀,B,F]
    rw [literalLiftComparisonOperator_lower_eq r]
  rw [hPair] at hLower
  exact hLower

end PeriodicAcoustic.Class63
