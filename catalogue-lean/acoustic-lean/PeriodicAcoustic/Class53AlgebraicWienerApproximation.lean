import PeriodicAcoustic.Class53AlgebraicStencilPolynomial
import PeriodicAcoustic.Class53HermitianNormalization

/-! Finite Gram approximants can preserve the input coefficient field.
The spectral normalization is chosen to be a positive integer square,
so its inverse and the final square-root scale are both rational. -/

noncomputable section

open UnitAddTorus Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace PeriodicAcoustic.Class53

private def scaleMatrixStencil (c : ℝ) (L : MatrixStencil) : MatrixStencil :=
  matrixStencilProduct [(0,c • (1 : MaterialMatrix))] L

private theorem scaleMatrixStencil_value (c : ℝ) (L : MatrixStencil) (x : Cell) :
    matrixStencilValue (scaleMatrixStencil c L) x = c • matrixStencilValue L x := by
  rw [scaleMatrixStencil, matrixStencilProduct_value, matrixStencilValue_cons, matrixStencilValue_nil,
    mFourier_zero, ContinuousMap.one_apply, one_smul, add_zero, Matrix.smul_mul, one_mul]

private theorem scaleMatrixStencil_coefficientsIn {K : Subfield ℂ} {c : ℝ}
    (hc : (c : ℂ) ∈ K) {L : MatrixStencil} (hL : L.CoefficientsIn K) :
    (scaleMatrixStencil c L).CoefficientsIn K := by
  have h := MatrixStencil.coefficientsIn_constant (K := K) hc
  rw [← RCLike.ofReal_eq_complex_ofReal, ← RCLike.real_smul_eq_coe_smul (K := ℂ)] at h
  exact h.product hL

private theorem exists_modeCube_of_matrixStencil (L : MatrixStencil) :
    ∃ R : ℕ, ∀ p ∈ L, p.1 ∈ modeCube R := by
  let size (r : Index) := Finset.univ.sup fun j : Fin 3 => (r j).natAbs
  let S := (L.map Prod.fst).toFinset
  refine ⟨S.sup size,fun p hp => ?_⟩
  have hP : p.1 ∈ S := List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,hp,rfl⟩)
  have hSize : size p.1 ≤ S.sup size := Finset.le_sup hP
  rw [modeCube, Fintype.mem_piFinset]
  intro j
  have hj : (p.1 j).natAbs ≤ size p.1 :=
    Finset.le_sup (f := fun i : Fin 3 => (p.1 i).natAbs) (Finset.mem_univ j)
  have h := hj.trans hSize
  exact Finset.mem_Icc.mpr (by omega)

/-- A positive finite Hermitian Fourier field admits arbitrarily accurate
finite Gram approximants using coefficients from the same subfield. -/
theorem exists_matrixStencil_Gram_approximation_in_subfield
    (K : Subfield ℂ) (L : MatrixStencil) (hLK : L.CoefficientsIn K)
    {a b ε : ℝ} (ha : 0 < a) (hab : a ≤ b) (hε : 0 < ε)
    (hHerm : ∀ x, (matrixStencilValue L x).IsHermitian)
    (hLow : ∀ x i, a ≤ (hHerm x).eigenvalues i)
    (hHigh : ∀ x i, (hHerm x).eigenvalues i ≤ b) :
    ∃ B : MatrixStencil, B.CoefficientsIn K ∧
      matrixWienerMass (fun x =>
        (matrixStencilValue B x)ᴴ * matrixStencilValue B x-matrixStencilValue L x) < ε := by
  obtain ⟨c,hc⟩ := exists_nat_ge (max b 1)
  have hc₁ : (1 : ℝ) ≤ c := (le_max_right b 1).trans hc
  let s : ℝ := (c : ℝ)*(c : ℝ)
  have hsB : b ≤ s := (le_max_left b 1).trans (hc.trans (by
    dsimp [s]
    nlinarith only [hc₁, mul_nonneg (show 0 ≤ (c : ℝ) by positivity) (sub_nonneg.mpr hc₁)]))
  have has : a ≤ s := hab.trans hsB
  have hs : 0 < s := ha.trans_le has
  have hcK : (c : ℂ) ∈ K := natCast_mem K c
  have hsK : ((s⁻¹ : ℝ) : ℂ) ∈ K := by
    simpa only [s, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_natCast] using
      K.inv_mem (K.mul_mem hcK hcK)
  let M : MatrixStencil := scaleMatrixStencil s⁻¹ L++[(0,-1)]
  have hMK : M.CoefficientsIn K := by
    apply (scaleMatrixStencil_coefficientsIn hsK hLK).append
    simpa only [neg_smul, one_smul] using MatrixStencil.coefficientsIn_constant (K.neg_mem K.one_mem)
  have hM (x : Cell) : matrixStencilValue M x = s⁻¹ • matrixStencilValue L x-1 := by
    simp [M, matrixStencilValue_append, scaleMatrixStencil_value, matrixStencilValue_cons,
      matrixStencilValue_nil, mFourier_zero, sub_eq_add_neg]
  have hMH (x : Cell) : (matrixStencilValue M x).IsHermitian := by
    rw [hM]
    exact ((hHerm x).smul (IsSelfAdjoint.all s⁻¹)).sub isHermitian_one
  let q := 1-a/s
  have hq : 0 ≤ q := sub_nonneg.mpr ((div_le_iff₀ hs).mpr (by simpa only [one_mul] using has))
  have hq₁ : q < 1 := sub_lt_self _ (div_pos ha hs)
  have hNorm (x : Cell) : ‖matrixStencilValue M x‖ ≤ q := by
    rw [hM, RCLike.real_smul_eq_coe_smul (K := ℂ),
      RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_inv]
    exact scaled_sub_one_operatorNorm_le _ (hHerm x) ha has (hLow x) (fun i => (hHigh x i).trans hsB)
  obtain ⟨R,hR⟩ := exists_modeCube_of_matrixStencil M
  have hLimit := tendsto_normalizedBinomialGramError_wiener_zero M R hR hq hq₁ hNorm hMH
  obtain ⟨N,hN⟩ := (hLimit.eventually (gt_mem_nhds (div_pos hε hs))).exists
  obtain ⟨B,hBK,hB⟩ := exists_matrixStencil_halfBinomial K M hMK N
  have hcK' : ((c : ℝ) : ℂ) ∈ K := by simp only [Complex.ofReal_natCast, hcK]
  refine ⟨scaleMatrixStencil c B,scaleMatrixStencil_coefficientsIn hcK' hBK,?_⟩
  have hGram :
      (fun x => (matrixStencilValue (scaleMatrixStencil c B) x)ᴴ *
        matrixStencilValue (scaleMatrixStencil c B) x-matrixStencilValue L x) =
      fun x => s • normalizedBinomialGramError M N x := by
    funext x
    rw [scaleMatrixStencil_value, Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hB, normalizedBinomialGramError]
    have hCancel : 1+matrixStencilValue M x = s⁻¹ • matrixStencilValue L x := by
      rw [hM]
      abel
    rw [hCancel, smul_sub, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  rw [hGram, matrixWienerMass_smul, abs_of_pos hs]
  exact (mul_lt_mul_of_pos_left hN hs).trans_eq (mul_div_cancel₀ ε hs.ne')

/-- Algebraic input coefficients admit an algebraic finite Gram
approximant to any prescribed Wiener tolerance. -/
theorem exists_algebraic_matrixStencil_Gram_approximation
    (L : MatrixStencil) (hL : ∀ p ∈ L, ∀ i j, IsAlgebraic ℚ (p.2 i j))
    {a b ε : ℝ} (ha : 0 < a) (hab : a ≤ b) (hε : 0 < ε)
    (hHerm : ∀ x, (matrixStencilValue L x).IsHermitian)
    (hLow : ∀ x i, a ≤ (hHerm x).eigenvalues i)
    (hHigh : ∀ x i, (hHerm x).eigenvalues i ≤ b) :
    ∃ B : MatrixStencil, (∀ p ∈ B, ∀ i j, IsAlgebraic ℚ (p.2 i j)) ∧
      matrixWienerMass (fun x =>
        (matrixStencilValue B x)ᴴ * matrixStencilValue B x-matrixStencilValue L x) < ε := by
  let K := (algebraicClosure ℚ ℂ).toSubfield
  have hLK : L.CoefficientsIn K := fun p hp i j => mem_algebraicClosure_iff.mpr (hL p hp i j)
  obtain ⟨B,hBK,hB⟩ :=
    exists_matrixStencil_Gram_approximation_in_subfield K L hLK ha hab hε hHerm hLow hHigh
  exact ⟨B,fun p hp i j => mem_algebraicClosure_iff.mp (hBK p hp i j),hB⟩

end PeriodicAcoustic.Class53
