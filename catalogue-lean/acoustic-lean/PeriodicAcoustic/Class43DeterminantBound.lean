import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-! The determinant perturbation estimate in the Hilbert operator norm. -/

noncomputable section

open scoped BigOperators InnerProductSpace
open InnerProductSpace

namespace PeriodicAcoustic.Class43

private theorem norm_orthonormalBasis_det_le_prod {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ H) (v : Fin n → H) :
    ‖b.toBasis.det v‖ ≤ ∏ i, ‖v i‖ := by
  have hdim : Module.finrank ℂ H = Fintype.card (Fin n) := Module.finrank_eq_card_basis b.toBasis
  let c := gramSchmidtOrthonormalBasis hdim v
  have he : b.toBasis.det v = b.toBasis.det c * c.toBasis.det v := by
    have hc := AlternatingMap.eq_smul_basis_det c.toBasis b.toBasis.det
    exact DFunLike.congr_fun hc v
  rw [he,norm_mul,b.det_to_matrix_orthonormalBasis c,one_mul]
  change ‖(gramSchmidtOrthonormalBasis hdim v).toBasis.det v‖ ≤ _
  rw [gramSchmidtOrthonormalBasis_det,norm_prod]
  apply Finset.prod_le_prod
  · intro i _
    exact norm_nonneg _
  · intro i _
    simpa only [c.orthonormal.1 i,one_mul] using norm_inner_le_norm (𝕜 := ℂ) (c i) (v i)

/-- For two endomorphisms of a complex Hilbert space of dimension `s`,
the determinant changes by at most `s C^(s−1)` times the operator-norm
error, when both operators have norm at most `C`. -/
theorem norm_det_sub_le_of_norm_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (A B : H →L[ℂ] H) {C : ℝ} (hA : ‖A‖ ≤ C) (hB : ‖B‖ ≤ C) :
    ‖A.det-B.det‖ ≤ (Module.finrank ℂ H : ℝ)*C^(Module.finrank ℂ H-1)*‖A-B‖ := by
  let n := Module.finrank ℂ H
  let e : OrthonormalBasis (Fin n) ℂ H := stdOrthonormalBasis ℂ H
  let x (i : Fin n) := A (e i)
  let y (i : Fin n) := B (e i)
  have hdet (T : H →L[ℂ] H) : e.toBasis.det (fun i => T (e i)) = T.det := by
    change e.toBasis.det (T.toLinearMap ∘ e.toBasis) = T.toLinearMap.det
    rw [Module.Basis.det_comp,Module.Basis.det_self,mul_one]
  have hC : 0 ≤ C := (norm_nonneg A).trans hA
  have hx : ‖x‖ ≤ C := (pi_norm_le_iff_of_nonneg hC).mpr fun i => by
    exact ((A.le_opNorm _).trans_eq (by rw [e.orthonormal.1 i,mul_one])).trans hA
  have hy : ‖y‖ ≤ C := (pi_norm_le_iff_of_nonneg hC).mpr fun i => by
    exact ((B.le_opNorm _).trans_eq (by rw [e.orthonormal.1 i,mul_one])).trans hB
  have hd : ‖x-y‖ ≤ ‖A-B‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => by
    exact (((A-B).le_opNorm (e i)).trans_eq (by rw [e.orthonormal.1 i,mul_one]))
  have hbound (v : Fin n → H) : ‖e.toBasis.det.toMultilinearMap v‖ ≤ 1 * ∏ i, ‖v i‖ := by
    change ‖e.toBasis.det v‖ ≤ 1 * ∏ i, ‖v i‖
    rw [one_mul]
    exact norm_orthonormalBasis_det_le_prod e v
  have h := e.toBasis.det.toMultilinearMap.norm_image_sub_le_of_bound zero_le_one hbound x y
  have h' : ‖A.det-B.det‖ ≤ (n:ℝ)*(max ‖x‖ ‖y‖)^(n-1)*‖x-y‖ := by
    have hxx : e.toBasis.det.toMultilinearMap x = A.det := hdet A
    have hyy : e.toBasis.det.toMultilinearMap y = B.det := hdet B
    rw [hxx,hyy,Fintype.card_fin,one_mul] at h
    exact h
  apply h'.trans
  gcongr
  exact max_le hx hy

/-- A determinant of an approximate map certifies a nonzero exact
determinant whenever its modulus exceeds the determinant error bound. -/
theorem det_ne_zero_of_approximation {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (A B : H →L[ℂ] H) {C err : ℝ} (hA : ‖A‖ ≤ C) (hB : ‖B‖ ≤ C)
    (hErr : ‖A-B‖ ≤ err)
    (hmargin : (Module.finrank ℂ H : ℝ)*C^(Module.finrank ℂ H-1)*err < ‖B.det‖) : A.det ≠ 0 := by
  intro hz
  have hC : 0 ≤ C := (norm_nonneg A).trans hA
  have h := norm_det_sub_le_of_norm_le A B hA hB
  rw [hz,zero_sub,norm_neg] at h
  exact hmargin.not_ge (h.trans (mul_le_mul_of_nonneg_left hErr (by positivity)))

end PeriodicAcoustic.Class43
