import PeriodicAcoustic.HermitianInertia

/-! Positive real scaling preserves the certified negative count and
the exclusion of zero eigenvalues. -/

noncomputable section

open Matrix QuadraticMap
open scoped Matrix BigOperators

namespace PeriodicAcoustic.Class52

open PeriodicAcoustic.Inertia

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private theorem realify_real_smul (r : ℝ) (A : Matrix ι ι ℂ) :
    realify ((r : ℂ) • A) = r • realify A := by
  ext (i | i) (j | j) <;> simp [realify,Complex.mul_re,Complex.mul_im,mul_neg]

private theorem isHermitian_nozero_iff_det_ne_zero {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (∀ i, hA.eigenvalues i ≠ 0) ↔ A.det ≠ 0 := by
  rw [hA.det_eq_prod_eigenvalues,Finset.prod_ne_zero_iff]
  simp

/-- An arbitrary positive real scaling preserves the negative
eigenvalue count and the absence of zero eigenvalues. In particular
an endpoint replay may remove its factor of fifty. -/
theorem hermitian_positiveScale_inertia {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    {r : ℝ} (hr : 0 < r) :
    let hR : ((r : ℂ) • A).IsHermitian := hA.smul (Complex.conj_ofReal r)
    {i | hR.eigenvalues i < 0}.ncard = {i | hA.eigenvalues i < 0}.ncard ∧
      ((∀ i, hR.eigenvalues i ≠ 0) ↔ ∀ i, hA.eigenvalues i ≠ 0) := by
  intro hR
  let Q := (realify A).toQuadraticForm'
  let V := (realify ((r : ℂ) • A)).toQuadraticForm'
  have hForm (x : (ι ⊕ ι) → ℝ) : V x = r*Q x := by
    dsimp only [V,Q]
    rw [realify_real_smul,form_apply,form_apply,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
  have hSig : sigNeg V = sigNeg Q := by
    apply le_antisymm
    · obtain ⟨S,hDim,hS⟩ := exists_finrank_eq_sigNeg_and_negDef V
      rw [← hDim]
      apply le_sigNeg_of_negDef
      intro v hv
      have h := hS v hv
      change 0 < -V (v : (ι ⊕ ι) → ℝ) at h
      change 0 < -Q (v : (ι ⊕ ι) → ℝ)
      rw [hForm,← mul_neg] at h
      exact (mul_pos_iff_of_pos_left hr).mp h
    · obtain ⟨S,hDim,hS⟩ := exists_finrank_eq_sigNeg_and_negDef Q
      rw [← hDim]
      apply le_sigNeg_of_negDef
      intro v hv
      have h := hS v hv
      change 0 < -Q (v : (ι ⊕ ι) → ℝ) at h
      change 0 < -V (v : (ι ⊕ ι) → ℝ)
      rw [hForm,← mul_neg]
      exact mul_pos hr h
  constructor
  · have h := (hermitian_eigenvalue_counts hR).1.symm.trans
      (hSig.trans (hermitian_eigenvalue_counts hA).1)
    omega
  · rw [isHermitian_nozero_iff_det_ne_zero,isHermitian_nozero_iff_det_ne_zero,Matrix.det_smul]
    simp [pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.ne')]

end PeriodicAcoustic.Class52
