import PeriodicAcoustic.Class53FiniteWienerApproximation
import PeriodicAcoustic.Class53HermitianNormalization

/-! Remove the normalization assumption in the finite Wiener
approximation using a positive uniform spectral interval. -/

noncomputable section

open UnitAddTorus Matrix
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace PeriodicAcoustic.Class53

private def matrixStencilScale (a : ℝ) (L : MatrixStencil) : MatrixStencil :=
  L.map fun p => (p.1, a • p.2)

private theorem matrixStencilScale_value (a : ℝ) (L : MatrixStencil) (x : Cell) :
    matrixStencilValue (matrixStencilScale a L) x = a • matrixStencilValue L x := by
  induction L with
  | nil => simp [matrixStencilScale, matrixStencilValue_nil]
  | cons p L ih =>
    rw [matrixStencilScale, List.map_cons, matrixStencilValue_cons, matrixStencilValue_cons]
    change mFourier p.1 x • (a • p.2)+matrixStencilValue (matrixStencilScale a L) x =
      a • (mFourier p.1 x • p.2+matrixStencilValue L x)
    rw [ih, smul_add, smul_comm (mFourier p.1 x) a]

private def normalizedMatrixStencil (L : MatrixStencil) (b : ℝ) : MatrixStencil :=
  matrixStencilScale b⁻¹ L++[(0, -1)]

private theorem normalizedMatrixStencil_value (L : MatrixStencil) (b : ℝ) (x : Cell) :
    matrixStencilValue (normalizedMatrixStencil L b) x = b⁻¹ • matrixStencilValue L x-1 := by
  rw [normalizedMatrixStencil, matrixStencilValue_append, matrixStencilScale_value]
  simp [matrixStencilValue_cons, matrixStencilValue_nil, mFourier_zero, sub_eq_add_neg]

private theorem exists_stencil_modeCube (L : MatrixStencil) :
    ∃ N : ℕ, ∀ p ∈ L, p.1 ∈ modeCube N := by
  let size (r : Index) : ℕ := Finset.univ.sup fun i : Fin 3 => (r i).natAbs
  let S := (L.map Prod.fst).toFinset
  refine ⟨S.sup size, fun p hp => ?_⟩
  have hp' : p.1 ∈ S := List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,hp,rfl⟩)
  have hpSize : size p.1 ≤ S.sup size := Finset.le_sup hp'
  rw [modeCube, Fintype.mem_piFinset]
  intro i
  have hi : (p.1 i).natAbs ≤ size p.1 :=
    Finset.le_sup (f := fun j : Fin 3 => (p.1 j).natAbs) (Finset.mem_univ i)
  have h := hi.trans hpSize
  exact Finset.mem_Icc.mpr (by omega)

/-- Every positive finite Hermitian Fourier matrix with a uniform
spectral interval can be approximated by a finite Gram square in the
unscaled Fourier Wiener norm. -/
theorem exists_matrixStencil_Gram_approximation_of_spectral_bounds
    (L : MatrixStencil) {a b ε : ℝ} (ha : 0 < a) (hab : a ≤ b) (hε : 0 < ε)
    (hHerm : ∀ x, (matrixStencilValue L x).IsHermitian)
    (hLow : ∀ x i, a ≤ (hHerm x).eigenvalues i)
    (hHigh : ∀ x i, (hHerm x).eigenvalues i ≤ b) :
    ∃ B : MatrixStencil,
      matrixWienerMass (fun x =>
        (matrixStencilValue B x)ᴴ*matrixStencilValue B x-matrixStencilValue L x) < ε := by
  have hb : 0 < b := ha.trans_le hab
  let K := normalizedMatrixStencil L b
  obtain ⟨N,hN⟩ := exists_stencil_modeCube K
  let q := 1-a/b
  have hq : 0 ≤ q := sub_nonneg.mpr ((div_le_iff₀ hb).mpr (by simpa only [one_mul] using hab))
  have hq1 : q < 1 := sub_lt_self _ (div_pos ha hb)
  have hK (x : Cell) : (matrixStencilValue K x).IsHermitian := by
    rw [normalizedMatrixStencil_value]
    exact ((hHerm x).smul (IsSelfAdjoint.all b⁻¹)).sub isHermitian_one
  have hNorm (x : Cell) : ‖matrixStencilValue K x‖ ≤ q := by
    rw [normalizedMatrixStencil_value, RCLike.real_smul_eq_coe_smul (K := ℂ),
      RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_inv]
    exact scaled_sub_one_operatorNorm_le _ (hHerm x) ha hab (hLow x) (hHigh x)
  obtain ⟨B,hB⟩ := exists_matrixStencil_Gram_approximation K N hN hq hq1 hNorm hK (div_pos hε hb)
  refine ⟨matrixStencilScale (Real.sqrt b) B, ?_⟩
  have hGram :
      (fun x => (matrixStencilValue (matrixStencilScale (Real.sqrt b) B) x)ᴴ *
        matrixStencilValue (matrixStencilScale (Real.sqrt b) B) x-matrixStencilValue L x) =
      fun x => b • ((matrixStencilValue B x)ᴴ*matrixStencilValue B x-(1+matrixStencilValue K x)) := by
    funext x
    rw [matrixStencilScale_value, Matrix.conjTranspose_smul, star_trivial,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hb.le, normalizedMatrixStencil_value]
    have hCancel : 1+(b⁻¹ • matrixStencilValue L x-1) = b⁻¹ • matrixStencilValue L x := by
      abel
    rw [hCancel, smul_sub, smul_smul, mul_inv_cancel₀ hb.ne', one_smul]
  rw [hGram, matrixWienerMass_smul, abs_of_pos hb]
  exact (mul_lt_mul_of_pos_left hB hb).trans_eq (mul_div_cancel₀ ε hb.ne')

end PeriodicAcoustic.Class53
