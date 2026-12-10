import PeriodicAcoustic.Class53AlgebraicResidual

/-! The algebraic Gram approximation and its literal residual can be
used in the exact positive-square completion. -/

noncomputable section

open UnitAddTorus Matrix
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator

namespace PeriodicAcoustic.Class53

/-- The approximating square and every residual Fourier coefficient
may be taken algebraic, with rational residual scales. For these very
choices the exact completed constant is strictly positive above aI. -/
theorem exists_algebraic_positiveFourierSquare_factorization
    (L : MatrixStencil) (hAlg : ∀ p ∈ L, ∀ i j, IsAlgebraic ℚ (p.2 i j))
    {a d b : ℝ} (ha : 0 < a) (hd : 0 < d) (hdb : d ≤ b)
    (hHerm : ∀ x, (matrixStencilValue L x).IsHermitian)
    (hLow : ∀ x i, d ≤ (hHerm x).eigenvalues i)
    (hHigh : ∀ x i, (hHerm x).eigenvalues i ≤ b) :
    ∃ (B R : MatrixStencil) (D : WeightedMatrixSquares (Option (orientedResidualFrequencies R))),
      (∀ p ∈ B, ∀ i j, IsAlgebraic ℚ (p.2 i j)) ∧
      (∀ x, matrixStencilValue R x =
        matrixStencilValue L x-(matrixStencilValue B x)ᴴ*matrixStencilValue B x) ∧
      matrixWienerMass (matrixStencilValue R) < a/2 ∧
      (∀ r i j, IsAlgebraic ℚ (matrixFourierCoefficient (matrixStencilValue R) r i j)) ∧
      (∀ r, matrixFourierCoefficient (matrixStencilValue R) r ≠ 0 →
        ∃ t : ℚ, ‖matrixFourierCoefficient (matrixStencilValue R) r‖ < (t : ℝ) ∧
          (t : ℝ) < 2*‖matrixFourierCoefficient (matrixStencilValue R) r‖) ∧
      (D.constant-a • (1 : MaterialMatrix)).PosDef ∧
      (∀ x, D.field x = (2*a) • (1 : MaterialMatrix)+matrixStencilValue L x) := by
  obtain ⟨B,R,hB,hR,hSmall,hRAlg,hScale⟩ :=
    exists_algebraic_Gram_residual_with_rational_scales L hAlg hd hdb
      (show 0 < a/2 by positivity) hHerm hLow hHigh
  have hRH (x : Cell) : (matrixStencilValue R x).IsHermitian := by
    rw [hR]
    exact (hHerm x).sub (Matrix.posSemidef_conjTranspose_mul_self _).isHermitian
  obtain ⟨D,hPos,hD⟩ := exists_residual_completedSquares_of_small_wiener a B R hRH hSmall
  refine ⟨B,R,D,hB,hR,hSmall,hRAlg,hScale,hPos,fun x => ?_⟩
  rw [hD,hR]
  abel

end PeriodicAcoustic.Class53
