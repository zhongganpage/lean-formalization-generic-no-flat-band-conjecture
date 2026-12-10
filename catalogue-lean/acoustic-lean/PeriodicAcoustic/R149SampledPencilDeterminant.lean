import PeriodicAcoustic.R149ProjectiveSampling
import PeriodicAcoustic.R149SpectralInertiaDeterminant

/-! Projective samples of the compressed Hermitian affine pencil. -/

noncomputable section

open Matrix
open scoped Matrix ComplexConjugate

namespace PeriodicAcoustic.Remark149

def realLinearCombination {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ)
    (x y : ℝ) : Matrix (Fin m) (Fin n) ℂ :=
  (x : ℂ) • A + (y : ℂ) • B

private theorem realLinearCombination_isHermitian {n : ℕ} (A B : Square n)
    (hA : Matrix.IsHermitian A) (hB : Matrix.IsHermitian B) (x y : ℝ) :
    Matrix.IsHermitian (realLinearCombination A B x y) := by
  rw [Matrix.IsHermitian, realLinearCombination, conjTranspose_add,
    conjTranspose_smul, conjTranspose_smul, hA.eq, hB.eq]
  simp

private theorem mul_realLinearCombination {l m n : ℕ} (L : Matrix (Fin l) (Fin m) ℂ)
    (A B : Matrix (Fin m) (Fin n) ℂ) (x y : ℝ) :
    L * realLinearCombination A B x y = realLinearCombination (L*A) (L*B) x y := by
  rw [realLinearCombination, realLinearCombination, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]

private theorem rowContraction_eq_projectiveCyclicMoment {n : ℕ}
    (J T₁ T₂ : Square n) (h₁ h₂ : Col n) (hJ : Matrix.IsHermitian J) (hU : IsUnit J)
    (x y : ℝ) (j : ℕ) :
    rowContraction (realLinearCombination h₁ h₂ x y)ᴴ
      (J⁻¹ * realLinearCombination h₁ h₂ x y)
      ((J⁻¹ * realLinearCombination T₁ T₂ x y)^j) =
      projectiveCyclicMoment J (J⁻¹*T₁) (J⁻¹*T₂) (fun i => (J⁻¹*h₁) i 0)
        (fun i => (J⁻¹*h₂) i 0) j x y := by
  let h := realLinearCombination h₁ h₂ x y
  let X := J⁻¹*h
  let S := J⁻¹ * realLinearCombination T₁ T₂ x y
  have hdet := (Matrix.isUnit_iff_isUnit_det J).mp hU
  have hX : J*X = h := Matrix.mul_nonsing_inv_cancel_left J h hdet
  change rowContraction hᴴ X (S^j) = _
  rw [← hX, conjugate_row_of_column J hJ, rowContraction_apply,
    projectiveCyclicMoment_eq_matrix]
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  have hS : S = (x : ℂ) • (J⁻¹*T₁) + (y : ℂ) • (J⁻¹*T₂) :=
    mul_realLinearCombination _ _ _ _ _
  have hCol : (fun i => X i 0) =
      (x : ℂ) • (fun i => (J⁻¹*h₁) i 0) + (y : ℂ) • (fun i => (J⁻¹*h₂) i 0) := by
    change (fun i => (J⁻¹ * realLinearCombination h₁ h₂ x y) i 0) = _
    rw [mul_realLinearCombination]
    rfl
  rw [← hS, ← hCol]
  rfl

/-- Testing 2κ+3 distinct projective deformation directions detects
whether every compressed first-order pencil is singular. -/
theorem hermitianCompressedPencil_zero_of_projective_probes {n : ℕ}
    (J T₁ T₂ : Square n) (h₁ h₂ : Col n) (c₁ c₂ : ℂ) (hJ : Matrix.IsHermitian J)
    (hT₁ : Matrix.IsHermitian T₁) (hT₂ : Matrix.IsHermitian T₂) (hU : IsUnit J)
    (samples : Finset ℝ) (infinity : Bool)
    (hc : 2*min (positiveEigenvalueCount hJ) (negativeEigenvalueCount hJ) + 3 ≤
      samples.card + if infinity then 1 else 0)
    (hfinite : ∀ x ∈ samples, ∀ r : ℝ,
      (hermitianCompressedPencil J (realLinearCombination T₁ T₂ x 1)
        (realLinearCombination h₁ h₂ x 1) ((x : ℂ)*c₁+c₂) r).det = 0)
    (hinfty : infinity = true → ∀ r : ℝ,
      (hermitianCompressedPencil J (realLinearCombination T₁ T₂ 1 0)
        (realLinearCombination h₁ h₂ 1 0) c₁ r).det = 0) :
    ∀ x y r : ℝ, (hermitianCompressedPencil J (realLinearCombination T₁ T₂ x y)
      (realLinearCombination h₁ h₂ x y) ((x : ℂ)*c₁+(y : ℂ)*c₂) r).det = 0 := by
  let κ := min (positiveEigenvalueCount hJ) (negativeEigenvalueCount hJ)
  have ht (x y : ℝ) := realLinearCombination_isHermitian T₁ T₂ hT₁ hT₂ x y
  have hm (x y : ℝ) (c : ℂ) := hermitianCompressedPencil_det_identically_zero_iff_inertia
    J (realLinearCombination T₁ T₂ x y) (realLinearCombination h₁ h₂ x y) c hJ (ht x y) hU
  have hFin (x : ℝ) (hx : x ∈ samples) := (hm x 1 _).mp (hfinite x hx)
  have hInf (h : infinity = true) := (hm 1 0 c₁).mp (hinfty h)
  have hDiag := diagonal_zero_of_projective_probes c₁ c₂ samples infinity (by omega)
    (fun x hx => (hFin x hx).1) (fun h => (hInf h).1)
  have hMom := cyclicMoments_zero_of_projective_probes J (J⁻¹*T₁) (J⁻¹*T₂)
    (fun i => (J⁻¹*h₁) i 0) (fun i => (J⁻¹*h₂) i 0) κ samples infinity hc
    (fun j hj x hx => (rowContraction_eq_projectiveCyclicMoment J T₁ T₂ h₁ h₂ hJ hU x 1 j) ▸
      (hFin x hx).2 j hj)
    (fun h j hj => (rowContraction_eq_projectiveCyclicMoment J T₁ T₂ h₁ h₂ hJ hU 1 0 j) ▸
      (hInf h).2 j hj)
  intro x y r
  apply (hm x y _).mpr ⟨hDiag x y, ?_⟩ r
  intro j hj
  rw [rowContraction_eq_projectiveCyclicMoment J T₁ T₂ h₁ h₂ hJ hU]
  exact hMom j hj x y

end PeriodicAcoustic.Remark149
