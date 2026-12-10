import PeriodicAcoustic.Class53WienerApproximation

/-! Realize the normalized Wiener approximation by actual finite matrix
Fourier stencils, including every polynomial entry. -/

noncomputable section

open UnitAddTorus Filter Matrix
open scoped BigOperators Matrix.Norms.L2Operator Matrix Polynomial Topology

namespace PeriodicAcoustic.Class53

/-- Evaluating a real polynomial on a finite matrix Fourier field again
has an exact finite matrix Fourier stencil. -/
theorem exists_matrixStencil_polynomial (L : MatrixStencil) (p : ℝ[X]) :
    ∃ B : MatrixStencil, ∀ x,
      matrixStencilValue B x = Polynomial.aeval (matrixStencilValue L x) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P, hP⟩ := hp
    obtain ⟨Q, hQ⟩ := hq
    exact ⟨P++Q, fun x => by rw [matrixStencilValue_append, hP, hQ, map_add]⟩
  | monomial k a =>
    let C : MatrixStencil := [(0, a • (1 : MaterialMatrix))]
    refine ⟨matrixStencilProduct C (matrixStencilPower L k), fun x => ?_⟩
    have hC : matrixStencilValue C x = a • (1 : MaterialMatrix) := by
      simp [C, matrixStencilValue_cons, matrixStencilValue_nil, mFourier_zero]
    rw [matrixStencilProduct_value, hC, matrixStencilPower_value, Polynomial.aeval_monomial,
      ← Algebra.smul_def, Matrix.smul_mul, one_mul]

/-- For a normalized, uniformly contractive Hermitian finite Fourier
matrix, its shifted square root can be approximated by a finite square
to any positive Fourier Wiener tolerance. -/
theorem exists_matrixStencil_Gram_approximation (L : MatrixStencil) (N : ℕ)
    (hL : ∀ p ∈ L, p.1 ∈ modeCube N) {q ε : ℝ}
    (hq : 0 ≤ q) (hq1 : q < 1) (hNorm : ∀ x, ‖matrixStencilValue L x‖ ≤ q)
    (hHermitian : ∀ x, (matrixStencilValue L x).IsHermitian) (hε : 0 < ε) :
    ∃ B : MatrixStencil,
      matrixWienerMass (fun x =>
        (matrixStencilValue B x)ᴴ*matrixStencilValue B x-(1+matrixStencilValue L x)) < ε := by
  have hLimit := tendsto_normalizedBinomialGramError_wiener_zero L N hL hq hq1 hNorm hHermitian
  obtain ⟨m, hm⟩ := (hLimit.eventually (gt_mem_nhds hε)).exists
  obtain ⟨B, hB⟩ := exists_matrixStencil_polynomial L (halfBinomialTruncation m)
  refine ⟨B, ?_⟩
  have hEq : (fun x => (matrixStencilValue B x)ᴴ*matrixStencilValue B x-(1+matrixStencilValue L x)) =
      normalizedBinomialGramError L m := by
    funext x
    simp only [hB, normalizedBinomialGramError]
  rw [hEq]
  exact hm

end PeriodicAcoustic.Class53
