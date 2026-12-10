import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Tactic

/-! The two-dimensional algebra used by the commuting angular quantizations. -/

noncomputable section

open Matrix
open scoped Matrix BigOperators Function

namespace PeriodicAcoustic.AngularBlocks

/-- An opposite-sign-free principal coefficient test: a symmetric quadratic
form killed by a nonzero linear factor is zero. -/
theorem principal_fourier_coefficient_zero (g : Fin 2 → ℂ) (hg : g ≠ 0)
    (K : Matrix (Fin 2) (Fin 2) ℂ) (hK : K.IsSymm)
    (h : ∀ ξ : Fin 2 → ℂ, (g ⬝ᵥ ξ) * (ξ ⬝ᵥ (K *ᵥ ξ)) = 0) : K = 0 := by
  let Q (ξ : Fin 2 → ℂ) := ξ ⬝ᵥ (K *ᵥ ξ)
  obtain ⟨j, hj⟩ : ∃ j, g j ≠ 0 := by
    by_contra! hzero
    exact hg (funext hzero)
  let v : Fin 2 → ℂ := Pi.single j 1
  have hv : g ⬝ᵥ v ≠ 0 := by
    fin_cases j <;> simpa [v, dotProduct] using hj
  have hQ (ξ : Fin 2 → ℂ) : Q ξ = 0 := by
    by_cases hx : g ⬝ᵥ ξ = 0
    · have hp : g ⬝ᵥ (ξ + v) ≠ 0 := by simpa [dotProduct_add, hx] using hv
      have hm : g ⬝ᵥ (ξ - v) ≠ 0 := by
        rw [dotProduct_sub, hx, zero_sub]
        exact neg_ne_zero.mpr hv
      have hpQ : Q (ξ + v) = 0 := (mul_eq_zero.mp (h _)).resolve_left hp
      have hmQ : Q (ξ - v) = 0 := (mul_eq_zero.mp (h _)).resolve_left hm
      have hvQ : Q v = 0 := (mul_eq_zero.mp (h _)).resolve_left hv
      have he : Q (ξ + v) + Q (ξ - v) = 2 * Q ξ + 2 * Q v := by
        simp only [Q, dotProduct, mulVec, Fin.sum_univ_two, Pi.add_apply, Pi.sub_apply]
        ring
      rw [hpQ, hmQ, hvQ, add_zero, mul_zero, add_zero] at he
      exact (mul_eq_zero.mp he.symm).resolve_left (by norm_num)
    · exact (mul_eq_zero.mp (h ξ)).resolve_left hx
  have ha : K 0 0 = 0 := by simpa [Q, dotProduct, mulVec, Fin.sum_univ_two] using hQ ![1, 0]
  have hb : K 1 1 = 0 := by simpa [Q, dotProduct, mulVec, Fin.sum_univ_two] using hQ ![0, 1]
  have hs : K 1 0 = K 0 1 := hK.apply 0 1
  have hc : K 0 1 = 0 := by
    have hc := hQ ![1, 1]
    simp [Q, dotProduct, mulVec, Fin.sum_univ_two, ha, hb, hs] at hc
    exact hc
  ext i j
  fin_cases i <;> fin_cases j <;> simp_all

/-- Real momentum tests already determine a complex symmetric Fourier coefficient. -/
theorem principal_fourier_coefficient_zero_of_real (g : Fin 2 → ℝ) (hg : g ≠ 0)
    (K : Matrix (Fin 2) (Fin 2) ℂ) (hK : K.IsSymm)
    (h : ∀ ξ : Fin 2 → ℝ, ((g ⬝ᵥ ξ : ℝ) : ℂ) *
      ((fun i => (ξ i : ℂ)) ⬝ᵥ (K *ᵥ fun i => (ξ i : ℂ))) = 0) : K = 0 := by
  let Q (ξ : Fin 2 → ℝ) := (fun i => (ξ i : ℂ)) ⬝ᵥ (K *ᵥ fun i => (ξ i : ℂ))
  obtain ⟨j, hj⟩ : ∃ j, g j ≠ 0 := by
    by_contra! hzero
    exact hg (funext hzero)
  let v : Fin 2 → ℝ := Pi.single j 1
  have hv : g ⬝ᵥ v ≠ 0 := by
    fin_cases j <;> simpa [v, dotProduct] using hj
  have hQ (ξ : Fin 2 → ℝ) : Q ξ = 0 := by
    have hQ' (x : Fin 2 → ℝ) (hx : g ⬝ᵥ x ≠ 0) : Q x = 0 :=
      (mul_eq_zero.mp (h x)).resolve_left (Complex.ofReal_ne_zero.mpr hx)
    by_cases hx : g ⬝ᵥ ξ = 0
    · have hp : g ⬝ᵥ (ξ + v) ≠ 0 := by simpa [dotProduct_add, hx] using hv
      have hm : g ⬝ᵥ (ξ - v) ≠ 0 := by
        rw [dotProduct_sub, hx, zero_sub]
        exact neg_ne_zero.mpr hv
      have he : Q (ξ + v) + Q (ξ - v) = 2 * Q ξ + 2 * Q v := by
        simp only [Q, dotProduct, mulVec, Fin.sum_univ_two, Pi.add_apply, Pi.sub_apply,
          Complex.ofReal_add, Complex.ofReal_sub]
        ring
      rw [hQ' _ hp, hQ' _ hm, hQ' _ hv, add_zero, mul_zero, add_zero] at he
      exact (mul_eq_zero.mp he.symm).resolve_left (by norm_num)
    · exact hQ' ξ hx
  have ha : K 0 0 = 0 := by simpa [Q, dotProduct, mulVec, Fin.sum_univ_two] using hQ ![1, 0]
  have hb : K 1 1 = 0 := by simpa [Q, dotProduct, mulVec, Fin.sum_univ_two] using hQ ![0, 1]
  have hs : K 1 0 = K 0 1 := hK.apply 0 1
  have hc : K 0 1 = 0 := by
    have hc := hQ ![1, 1]
    simp [Q, dotProduct, mulVec, Fin.sum_univ_two, ha, hb, hs] at hc
    exact hc
  ext i j
  fin_cases i <;> fin_cases j <;> simp_all

private theorem skew_two_eq_zero_of_mulVec_zero {X : Matrix (Fin 2) (Fin 2) ℝ}
    (hX : Xᵀ = -X) {v : Fin 2 → ℝ} (hv : v ≠ 0) (h : X *ᵥ v = 0) : X = 0 := by
  have hdiag (i : Fin 2) : X i i = 0 := by
    have hd := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M i i) hX
    simp only [transpose_apply, Matrix.neg_apply] at hd
    linarith
  have hs : X 1 0 = -X 0 1 := by
    simpa only [transpose_apply, Matrix.neg_apply] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hX
  have hz : X 0 1 = 0 := by
    by_contra hn
    have h₀ := congrFun h 0
    have h₁ := congrFun h 1
    simp only [mulVec, dotProduct, Fin.sum_univ_two, hdiag, hs, zero_mul, zero_add,
      add_zero, Pi.zero_apply] at h₀ h₁
    apply hv
    funext i
    fin_cases i
    · exact (mul_eq_zero.mp h₁).resolve_left (neg_ne_zero.mpr hn)
    · exact (mul_eq_zero.mp h₀).resolve_left hn
  ext i j
  fin_cases i <;> fin_cases j <;> simp_all

/-- In two dimensions, symmetric matrices with the same generalized
eigenvector commute in the inverse metric. -/
theorem common_metric_eigenvector_cross_commute {G K L : Matrix (Fin 2) (Fin 2) ℝ}
    (hG : G.IsSymm) (hGinv : IsUnit G.det) (hK : K.IsSymm) (hL : L.IsSymm) {v : Fin 2 → ℝ} (hv : v ≠ 0)
    (a b : ℝ) (hKv : (G⁻¹ * K) *ᵥ v = a • v) (hLv : (G⁻¹ * L) *ᵥ v = b • v) :
    K * G⁻¹ * L = L * G⁻¹ * K := by
  let X := K * G⁻¹ * L - L * G⁻¹ * K
  have hX : Xᵀ = -X := by
    simp only [X, transpose_sub, transpose_mul, transpose_nonsing_inv, hG.eq, hK.eq, hL.eq]
    rw [neg_sub, Matrix.mul_assoc, Matrix.mul_assoc]
  have hCross (P : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) (hc : (G⁻¹ * P) *ᵥ v = c • v) :
      (K * G⁻¹ * P) *ᵥ v = c • (K *ᵥ v) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hc, Matrix.mulVec_smul]
  have hCross' : (L * G⁻¹ * K) *ᵥ v = a • (L *ᵥ v) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hKv, Matrix.mulVec_smul]
  have hG' (P : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) (hc : (G⁻¹ * P) *ᵥ v = c • v) :
      P *ᵥ v = c • (G *ᵥ v) := by
    have h := congrArg G.mulVec hc
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv G hGinv, one_mul, Matrix.mulVec_smul] at h
    exact h
  have hzero : X *ᵥ v = 0 := by
    change (K * G⁻¹ * L - L * G⁻¹ * K) *ᵥ v = 0
    rw [Matrix.sub_mulVec, hCross L b hLv, hCross', hG' K a hKv, hG' L b hLv]
    rw [smul_smul, smul_smul, mul_comm, sub_self]
  exact sub_eq_zero.mp (skew_two_eq_zero_of_mulVec_zero hX hv hzero)

/-- The potential Fourier equation supplies a common real generalized eigenvector. -/
theorem real_metric_eigenvector_of_fourier
    {G K : Matrix (Fin 2) (Fin 2) ℝ} (hGinv : IsUnit G.det) (v : Fin 2 → ℝ)
    {c₀ c : ℂ} (hc₀ : c₀ ≠ 0)
    (hCoeff : ∀ i : Fin 2, c * (((G *ᵥ v) i : ℝ) : ℂ) = c₀ * (((K *ᵥ v) i : ℝ) : ℂ)) :
    (G⁻¹ * K) *ᵥ v = (c / c₀).re • v := by
  have hKv : K *ᵥ v = (c / c₀).re • (G *ᵥ v) := by
    funext i
    have hC : (((K *ᵥ v) i : ℝ) : ℂ) = (c / c₀) * (((G *ᵥ v) i : ℝ) : ℂ) := by
      apply (mul_right_inj' hc₀).mp
      rw [← mul_assoc, mul_div_cancel₀ c hc₀, ← hCoeff]
    simpa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using congrArg Complex.re hC
  rw [← Matrix.mulVec_mulVec, hKv, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hGinv,
    Matrix.one_mulVec]

/-- Crossed potential gradients agree once the inverse-metric products agree. -/
theorem crossed_gradients_of_inverse_metric_commute
    {G K L : Matrix (Fin 2) (Fin 2) ℝ} (hGinv : IsUnit G.det) (hCross : K * G⁻¹ * L = L * G⁻¹ * K)
    (p q r : Fin 2 → ℝ) (hK : G *ᵥ q = K *ᵥ p) (hL : G *ᵥ r = L *ᵥ p) : K *ᵥ r = L *ᵥ q := by
  have hl : r = (G⁻¹ * L) *ᵥ p := by
    have h := congrArg G⁻¹.mulVec hL
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hGinv, Matrix.one_mulVec] using h
  have hk : q = (G⁻¹ * K) *ᵥ p := by
    have h := congrArg G⁻¹.mulVec hK
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hGinv, Matrix.one_mulVec] using h
  rw [hl, hk, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hCross]

/-- Restricted angular quantizations have joint eigenspaces spanning the
entire finite-dimensional reference eigenspace. -/
theorem joint_eigenspaces_span {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (T : ι → Module.End ℂ H) (hT : ∀ i, (T i).IsSymmetric)
    (hComm : Pairwise (Commute on T)) :
    (⨆ χ : ι → ℂ, ⨅ i, Module.End.eigenspace (T i) (χ i)) = ⊤ :=
  LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute hT hComm

def jointSubspace {H ι : Type*} [AddCommGroup H] [Module ℂ H]
    (T : ι → Module.End ℂ H) (χ : ι → ℂ) : Submodule ℂ H :=
  ⨅ i, Module.End.eigenspace (T i) (χ i)

/-- Each reference block admits one basis of eigenvectors common to every
angular quantization. -/
theorem exists_joint_eigenbasis {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (T : ι → Module.End ℂ H) (hT : ∀ i, (T i).IsSymmetric)
    (hComm : Pairwise (Commute on T)) :
    ∃ B : Module.Basis (Σ χ : ι → ℂ, Fin (Module.finrank ℂ (jointSubspace T χ))) ℂ H,
      ∀ j i, T i (B j) = (j.1 i) • B j := by
  classical
  let W := jointSubspace T
  let b (χ : ι → ℂ) := Module.finBasis ℂ (W χ)
  have h : DirectSum.IsInternal W := LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute hT hComm
  refine ⟨h.collectedBasis b, fun j i => ?_⟩
  have hj : h.collectedBasis b j ∈ W j.1 := h.collectedBasis_mem b j
  exact Module.End.mem_eigenspace_iff.mp (iInf_le (fun k => Module.End.eigenspace (T k) (j.1 k)) i hj)

/-- Under the cited nonflat classification, the two common quantum generators
and the scalar constants span the entire family. Reference commutation then
gives pairwise commutation in the family. -/
theorem pairwise_commute_of_two_generators {A ι : Type*} [Ring A] [Algebra ℝ A]
    (P₀ P₁ : A) (hP : Commute P₀ P₁) (P : ι → A)
    (hSpan : ∀ j, ∃ a b c : ℝ, P j = a • P₀ + b • P₁ + algebraMap ℝ A c) :
    ∀ i j, Commute (P i) (P j) := by
  intro i j
  obtain ⟨a, b, c, hi⟩ := hSpan i
  obtain ⟨a', b', c', hj⟩ := hSpan j
  rw [hi, hj]
  apply Commute.add_left
  · apply Commute.add_left
    · exact (Commute.add_right (Commute.add_right ((Commute.refl P₀).smul_left a |>.smul_right a')
        ((hP.smul_left a).smul_right b')) (Algebra.commutes c' _).symm)
    · exact (Commute.add_right (Commute.add_right ((hP.symm.smul_left b).smul_right a')
        (((Commute.refl P₁).smul_left b).smul_right b')) (Algebra.commutes c' _).symm)
  · exact Algebra.commutes c _

end PeriodicAcoustic.AngularBlocks

