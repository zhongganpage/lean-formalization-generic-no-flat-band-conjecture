import PeriodicAcoustic.Class53AlgebraicWienerApproximation
import PeriodicAcoustic.Class53PositiveFourierFactorization

/-! Algebraic Gram approximants and consolidated residual coefficients,
with rational scales for all nonzero conjugate pairs. -/

noncomputable section

open UnitAddTorus Matrix
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator

namespace PeriodicAcoustic.Class53

private theorem algebraicConj {z : ℂ} (hz : IsAlgebraic ℚ z) : IsAlgebraic ℚ (conj z) := by
  exact mem_algebraicClosure_iff.mp
    ((map_mem_algebraicClosure_iff (Complex.conjAe.restrictScalars ℚ).toAlgHom).mpr
      (mem_algebraicClosure_iff.mpr hz))

theorem MatrixStencil.CoefficientsIn.adjoint {K : Subfield ℂ}
    (hConj : ∀ z ∈ K, conj z ∈ K) {L : MatrixStencil} (hL : L.CoefficientsIn K) :
    (matrixStencilAdjoint L).CoefficientsIn K := by
  intro p hp i j
  rw [matrixStencilAdjoint] at hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  change conj (q.2 j i) ∈ K
  exact hConj _ (hL q hq j i)

theorem MatrixStencil.CoefficientsIn.matrixFourierCoefficient {K : Subfield ℂ}
    {L : MatrixStencil} (hL : L.CoefficientsIn K) (r : Index) (i j : Fin 3) :
    matrixFourierCoefficient (matrixStencilValue L) r i j ∈ K := by
  induction L with
  | nil =>
    rw [Class53.matrixFourierCoefficient_stencil]
    exact K.zero_mem
  | cons p L ih =>
    have hp := hL p (List.mem_cons_self) i j
    have hTail : MatrixStencil.CoefficientsIn L K := fun q hq => hL q (List.mem_cons_of_mem _ hq)
    rw [Class53.matrixFourierCoefficient_stencil_cons]
    by_cases he : p.1 = r
    · simp only [he, ite_true, Matrix.add_apply]
      exact K.add_mem hp (ih hTail)
    · simp only [he, ite_false, zero_add]
      exact ih hTail

/-- The finite Wiener approximation preserves algebraicity both before
and after consolidating repeated residual frequencies. Every nonzero
residual coefficient admits a rational scale within the source budget. -/
theorem exists_algebraic_Gram_residual_with_rational_scales
    (L : MatrixStencil) (hL : ∀ p ∈ L, ∀ i j, IsAlgebraic ℚ (p.2 i j))
    {a b ε : ℝ} (ha : 0 < a) (hab : a ≤ b) (hε : 0 < ε)
    (hHerm : ∀ x, (matrixStencilValue L x).IsHermitian)
    (hLow : ∀ x i, a ≤ (hHerm x).eigenvalues i)
    (hHigh : ∀ x i, (hHerm x).eigenvalues i ≤ b) :
    ∃ B R : MatrixStencil, (∀ p ∈ B, ∀ i j, IsAlgebraic ℚ (p.2 i j)) ∧
      (∀ x, matrixStencilValue R x =
        matrixStencilValue L x-(matrixStencilValue B x)ᴴ * matrixStencilValue B x) ∧
      matrixWienerMass (matrixStencilValue R) < ε ∧
      (∀ r i j, IsAlgebraic ℚ (matrixFourierCoefficient (matrixStencilValue R) r i j)) ∧
      (∀ r, matrixFourierCoefficient (matrixStencilValue R) r ≠ 0 →
        ∃ t : ℚ, ‖matrixFourierCoefficient (matrixStencilValue R) r‖ < (t : ℝ) ∧
          (t : ℝ) < 2*‖matrixFourierCoefficient (matrixStencilValue R) r‖) := by
  obtain ⟨B,hB,hApprox⟩ :=
    exists_algebraic_matrixStencil_Gram_approximation L hL ha hab hε hHerm hLow hHigh
  let K := (algebraicClosure ℚ ℂ).toSubfield
  have hLK : L.CoefficientsIn K := fun p hp i j => mem_algebraicClosure_iff.mpr (hL p hp i j)
  have hBK : B.CoefficientsIn K := fun p hp i j => mem_algebraicClosure_iff.mpr (hB p hp i j)
  have hAdj := hBK.adjoint (fun z hz =>
    mem_algebraicClosure_iff.mpr (algebraicConj (mem_algebraicClosure_iff.mp hz)))
  let G := matrixStencilProduct (matrixStencilAdjoint B) B
  let M : MatrixStencil := [(0,-1)]
  let R := L++matrixStencilProduct M G
  have hM : M.CoefficientsIn K := by
    simpa only [M, neg_smul, one_smul] using
      MatrixStencil.coefficientsIn_constant (K.neg_mem K.one_mem)
  have hRK : R.CoefficientsIn K := hLK.append (hM.product (hAdj.product hBK))
  have hVal (x : Cell) :
      matrixStencilValue R x =
        matrixStencilValue L x-(matrixStencilValue B x)ᴴ * matrixStencilValue B x := by
    rw [show R = L++matrixStencilProduct M G from rfl, matrixStencilValue_append,
      matrixStencilProduct_value, show G = matrixStencilProduct (matrixStencilAdjoint B) B from rfl,
      matrixStencilProduct_value, matrixStencilAdjoint_value]
    simp [M, matrixStencilValue_cons, matrixStencilValue_nil, mFourier_zero, sub_eq_add_neg]
  have hApproxR : matrixWienerMass (matrixStencilValue R) < ε := by
    have hN : matrixStencilValue R = fun x =>
        (-1 : ℝ) • ((matrixStencilValue B x)ᴴ * matrixStencilValue B x-matrixStencilValue L x) := by
      funext x
      rw [hVal, neg_one_smul, neg_sub]
    rw [hN, matrixWienerMass_smul, abs_neg, abs_one, one_mul]
    exact hApprox
  exact ⟨B,R,hB,hVal,hApproxR,
    fun r i j => mem_algebraicClosure_iff.mp (hRK.matrixFourierCoefficient r i j),
    fun _ hn => exists_rational_residual_scale hn⟩

end PeriodicAcoustic.Class53
