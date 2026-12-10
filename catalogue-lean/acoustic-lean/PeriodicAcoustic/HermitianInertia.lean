import PeriodicAcoustic.InertiaCertificate
import Mathlib.Data.Matrix.Block

/-! Realification turns a complex Hermitian comparison into a real symmetric
matrix of double size. The doubled signature counts eigenvalues with their
complex multiplicities, including at a singular threshold. -/

noncomputable section

open Matrix QuadraticMap
open scoped Matrix BigOperators

namespace PeriodicAcoustic.Inertia

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def realify (A : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  fromBlocks (A.map Complex.re) (-(A.map Complex.im)) (A.map Complex.im) (A.map Complex.re)

omit [DecidableEq ι] in
theorem realify_mul (A B : Matrix ι ι ℂ) : realify (A * B) = realify A * realify B := by
  unfold realify
  rw [fromBlocks_multiply]
  ext (i | i) (j | j) <;>
    simp [Matrix.mul_apply, Complex.mul_re, Complex.mul_im,
      Finset.sum_add_distrib, Finset.sum_sub_distrib] <;> ring

omit [Fintype ι] [DecidableEq ι] in
theorem realify_adjoint (A : Matrix ι ι ℂ) : realify Aᴴ = (realify A)ᵀ := by
  ext (i | i) (j | j) <;> simp [realify, Matrix.transpose_apply, Matrix.conjTranspose_apply]

omit [Fintype ι] in
theorem realify_one : realify (1 : Matrix ι ι ℂ) = 1 := by
  ext (i | i) (j | j) <;> by_cases h : i = j <;> simp [realify, Matrix.one_apply, h]

omit [Fintype ι] in
theorem realify_diagonal (d : ι → ℝ) :
    realify (diagonal (fun i => (d i : ℂ))) = diagonal (Sum.elim d d) := by
  ext (i | i) (j | j) <;> by_cases h : i = j <;> simp [realify, h]

omit [Fintype ι] [DecidableEq ι] in
private theorem count_doubled (w : ι → ℝ) (P : ℝ → Prop) :
    {i : ι ⊕ ι | P (Sum.elim w w i)}.ncard = 2 * {i : ι | P (w i)}.ncard := by
  let s := {i : ι | P (w i)}
  have he : {i : ι ⊕ ι | P (Sum.elim w w i)} = Set.sumEquiv.symm (s, s) := by
    ext (i | i) <;> simp [s]
  rw [he, Set.ncard_sumEquiv_symm_apply, two_mul]

/-- For a Hermitian complex matrix each signed complex eigenvalue contributes
two real directions of the same sign; zero eigenvalues contribute to neither count. -/
theorem hermitian_eigenvalue_counts {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    sigNeg (realify A).toQuadraticForm' = 2 * {i | hA.eigenvalues i < 0}.ncard ∧
      sigPos (realify A).toQuadraticForm' = 2 * {i | 0 < hA.eigenvalues i}.ncard := by
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
  have hu : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hspec : A = U * diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ := hA.spectral_theorem
  let T := realify Uᴴ
  have hi : realify U * T = 1 := by
    change realify U * realify Uᴴ = 1
    rw [← realify_mul, hu, realify_one]
  have hmat : realify A = Tᵀ * diagonal (Sum.elim hA.eigenvalues hA.eigenvalues) * T := by
    have ht : Tᵀ = realify U := by simp [T, realify_adjoint]
    rw [ht]
    calc
      realify A = realify (U * diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ) := congrArg realify hspec
      _ = _ := by rw [realify_mul, realify_mul, realify_diagonal]
  obtain ⟨hn, hp⟩ := signature_of_congruence _ _ _ _ hi hmat
  exact ⟨hn.trans (count_doubled _ (fun x => x < 0)), hp.trans (count_doubled _ (fun x => 0 < x))⟩

/-- The complex matrix reconstructed from two exact rational component matrices. -/
def gaussianMatrix (R I : Matrix ι ι ℚ) : Matrix ι ι ℂ :=
  fun i j => ⟨(R i j : ℝ), (I i j : ℝ)⟩

theorem realify_gaussianMatrix (R I : Matrix ι ι ℚ) :
    realify (gaussianMatrix R I) = realMatrix (fromBlocks R (-I) I R) := by
  ext (i | i) (j | j) <;> simp [realify, gaussianMatrix, realMatrix, RingHom.mapMatrix_apply]

/-- A successful rational factorization of the doubled comparison recovers
exact complex eigenvalue counts. -/
theorem RationalFactor.hermitian_counts (c : RationalFactor (ι ⊕ ι))
    (R I : Matrix ι ι ℚ) (hA : (gaussianMatrix R I).IsHermitian)
    (hc : c.passes (fromBlocks R (-I) I R) = true) :
    2 * {i | hA.eigenvalues i < 0}.ncard = c.negativeCount ∧
      2 * {i | 0 < hA.eigenvalues i}.ncard = c.positiveCount := by
  have hs := hermitian_eigenvalue_counts hA
  rw [realify_gaussianMatrix] at hs
  have ht := c.sound _ hc
  exact ⟨hs.1.symm.trans ht.1, hs.2.symm.trans ht.2⟩

namespace GaussianExample

def imPart : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; -1, 0]

def factor : RationalFactor (Fin 2 ⊕ Fin 2) where
  transform := fromBlocks !![1, 0; 1, 0] !![0, -1; 0, 1] !![0, 1; 0, 1] !![1, 0; -1, 0]
  leftInverse := fromBlocks !![1/2, 1/2; 0, 0] !![0, 0; 1/2, 1/2]
    !![0, 0; -1/2, 1/2] !![1/2, -1/2; 0, 0]
  pivots := Sum.elim ![1/2, -1/2] ![1/2, -1/2]

theorem hermitian : (gaussianMatrix 0 imPart).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [Matrix.conjTranspose_apply, gaussianMatrix, imPart]

/-- The matrix with purely imaginary off-diagonal entries i and -i has one
strictly negative and one strictly positive complex eigenvalue. -/
theorem eigenvalue_counts :
    {i | hermitian.eigenvalues i < 0}.ncard = 1 ∧
      {i | 0 < hermitian.eigenvalues i}.ncard = 1 := by
  have hc : factor.passes (fromBlocks 0 (-imPart) imPart 0) = true := by decide +kernel
  obtain ⟨hn, hp⟩ := factor.hermitian_counts 0 imPart hermitian hc
  rw [show factor.negativeCount = 2 by decide +kernel] at hn
  rw [show factor.positiveCount = 2 by decide +kernel] at hp
  omega

end GaussianExample

end PeriodicAcoustic.Inertia
