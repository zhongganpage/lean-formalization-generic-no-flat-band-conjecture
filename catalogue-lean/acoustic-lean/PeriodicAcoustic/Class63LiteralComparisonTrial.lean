import PeriodicAcoustic.Class63LiteralComparisonOperator
import PeriodicAcoustic.Class63PositiveComparisonTrial
import PeriodicAcoustic.Class63LiteralComparisonDimension

/-! The nonsingular balanced lower comparison yields a positive
trial subspace of exactly half the core lift dimension. -/

noncomputable section

open Matrix
open scoped Matrix InnerProductSpace

namespace PeriodicAcoustic.Class63

open Class59

private theorem euclideanComparison_pairing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (z : ι → ℂ) :
    inner ℂ (WithLp.toLp 2 z) (A.toEuclideanLin (WithLp.toLp 2 z)) =
      star z ⬝ᵥ A *ᵥ z := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
  rfl

set_option maxRecDepth 2400 in
theorem exists_literalLower_positiveComparisonTrial (i : Fin 7)
    (hNeg : {j | (finiteComparisonMatrix_isHermitian (windowRow i) false).eigenvalues j < 0}.ncard =
      (windowRow i).negativeCount)
    (hNz : ∀ j, (finiteComparisonMatrix_isHermitian (windowRow i) false).eigenvalues j ≠ 0) :
    ∃ δ > (0 : ℝ),
      ∃ J : (lowerComparisonPositiveLabels i → ℂ) →ₗ[ℂ] FiniteLiftRows (transverseDisk (windowRow i)),
        Function.Injective J ∧
        Module.finrank ℂ (lowerComparisonPositiveLabels i → ℂ) =
          Module.finrank ℂ (FiniteCoreRows (transverseDisk (windowRow i))) ∧
        ∀ u, δ*‖J u‖^2 ≤ (inner ℂ (J u)
          (literalLiftComparisonOperator (windowRow i) false (J u))).re := by
  let A := finiteComparisonMatrix (windowRow i) false
  let hA := finiteComparisonMatrix_isHermitian (windowRow i) false
  obtain ⟨δ,hδ,J,hJ,hGap⟩ := exists_positiveComparison_trial A hA
  let V := (WithLp.linearEquiv 2 ℂ (FiniteLiftIndex (windowRow i) → ℂ)).symm
  refine ⟨δ,hδ,V.toLinearMap.comp J,V.injective.comp hJ,finrank_lowerComparison_positive i hNeg hNz,?_⟩
  intro u
  change δ*‖WithLp.toLp 2 (J u)‖^2 ≤
    (inner ℂ (WithLp.toLp 2 (J u)) (A.toEuclideanLin (WithLp.toLp 2 (J u)))).re
  rw [euclideanComparison_pairing]
  exact hGap u

end PeriodicAcoustic.Class63
