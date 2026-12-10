import PeriodicAcoustic.R149KernelComplement
import PeriodicAcoustic.R149FiniteMomentDeterminant
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Orthogonal coordinates for a Hermitian velocity of corank one. -/

noncomputable section

open Matrix
open scoped InnerProductSpace Matrix ComplexConjugate

namespace PeriodicAcoustic.Remark149

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private theorem inner_toMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ V) (J : Module.End ℂ V) (i j : ι) :
    LinearMap.toMatrix b.toBasis b.toBasis J i j = inner ℂ (b i) (J (b j)) := by
  rw [LinearMap.toMatrix_apply]
  exact b.repr_apply_apply (J (b j)) i

private theorem inner_matrix_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → V) (A : Module.End ℂ V) (hA : A.IsSymmetric) :
    Matrix.IsHermitian (Matrix.of (fun i j => inner ℂ (f i) (A (f j)))) := by
  ext i j
  rw [conjTranspose_apply, Matrix.of_apply, Complex.star_def, inner_conj_symm, hA]
  rfl

omit [InnerProductSpace ℂ V] in
private theorem unit_norm_not_zero (w : V) (hw : ‖w‖ = 1) : w ≠ 0 := by
  intro h
  simp [h] at hw

/-- Extending a unit radical vector by an orthonormal basis of the
orthogonal complement gives the exact Schur block and its invertible
lower velocity. -/
theorem corank_one_hermitian_pencil_blocks [FiniteDimensional ℂ V] (n : ℕ)
    (hDim : Module.finrank ℂ V = n+1)
    (J : Module.End ℂ V) (hJ : J.IsSymmetric)
    (w : V) (hw : ‖w‖ = 1) (hker : J.ker = ℂ ∙ w) :
    ∃ (b : OrthonormalBasis (Fin 1 ⊕ Fin n) ℂ V) (JQ : Square n),
      b (.inl 0) = w ∧ IsUnit JQ ∧ Matrix.IsHermitian JQ ∧
      ∀ T : Module.End ℂ V, T.IsSymmetric →
        ∃ (TQ : Square n) (h : Col n) (c : ℂ), Matrix.IsHermitian TQ ∧
          (∀ r : ℝ, LinearMap.toMatrix b.toBasis b.toBasis ((r : ℂ) • J + T) =
            hermitianCompressedPencil JQ TQ h c r) := by
  let hDimension : Fact (Module.finrank ℂ V = n+1) := ⟨hDim⟩
  let q : OrthonormalBasis (Fin n) ℂ (J.kerᗮ) := by
    rw [hker]
    exact OrthonormalBasis.fromOrthogonalSpanSingleton n (unit_norm_not_zero w hw)
  let v : Fin 1 ⊕ Fin n → V := Sum.elim (fun _ => w) (fun i => (q i : V))
  have hWmem : w ∈ J.ker := by
    rw [hker]
    exact Submodule.mem_span_singleton_self w
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        have hij : i = j := Subsingleton.elim _ _
        subst j
        simp [v, inner_self_eq_norm_sq_to_K, hw]
      | inr j =>
        have hz := (Submodule.mem_orthogonal J.ker _).mp (q j).property w hWmem
        simpa [v] using hz
    | inr i =>
      cases j with
      | inl j =>
        have hz := (Submodule.mem_orthogonal' J.ker _).mp (q i).property w hWmem
        simpa [v] using hz
      | inr j =>
        simpa [v] using (orthonormal_iff_ite.mp q.orthonormal) i j
  have hCard : Fintype.card (Fin 1 ⊕ Fin n) = Module.finrank ℂ V := by
    simp [hDim, Nat.add_comm]
  let B := basisOfLinearIndependentOfCardEqFinrank hv.linearIndependent hCard
  let b := B.toOrthonormalBasis (by simpa [B] using hv)
  have hb (i : Fin 1 ⊕ Fin n) : b i = v i := by
    apply congrFun
    unfold b
    rw [Module.Basis.coe_toOrthonormalBasis,
      show ⇑B = v from coe_basisOfLinearIndependentOfCardEqFinrank hv.linearIndependent hCard]
  let JQ : Square n := Matrix.of (fun i j => inner ℂ (q i : V) (J (q j)))
  have hOnQ : JQ = LinearMap.toMatrix q.toBasis q.toBasis (kernelOrthogonalVelocity J hJ) := by
    ext i j
    rw [inner_toMatrix]
    rfl
  refine ⟨b, JQ, hb _, ?_, inner_matrix_isHermitian _ J hJ, ?_⟩
  · rw [hOnQ]
    exact kernelOrthogonalVelocity_toMatrix_isUnit J hJ q.toBasis
  · intro T hT
    let TQ : Square n := Matrix.of (fun i j => inner ℂ (q i : V) (T (q j)))
    let h : Col n := Matrix.of (fun i _ => inner ℂ (q i : V) (T w))
    let c := inner ℂ w (T w)
    refine ⟨TQ, h, c, inner_matrix_isHermitian _ T hT, fun r => ?_⟩
    have hw0 : J w = 0 := LinearMap.mem_ker.mp hWmem
    ext i j
    rw [inner_toMatrix, hb, hb]
    cases i <;> cases j
    · simp [v, c, hermitianCompressedPencil, hw0]
    · simp only [v, Sum.elim_inl, Sum.elim_inr, LinearMap.add_apply, LinearMap.smul_apply,
        inner_add_right, inner_smul_right, ← hJ w, hw0, inner_zero_left, mul_zero, zero_add,
        hermitianCompressedPencil, fromBlocks_apply₁₂, conjTranspose_apply, h, Matrix.of_apply,
        Complex.star_def, inner_conj_symm]
      rw [hT]
    · simp [v, h, hermitianCompressedPencil, hw0]
    · simp [v, JQ, TQ, hermitianCompressedPencil, inner_add_right]
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right]
      rfl

end PeriodicAcoustic.Remark149
