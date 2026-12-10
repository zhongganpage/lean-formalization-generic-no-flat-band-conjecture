import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Exact Banach-algebra conjugation is the norm-convergent exponential
of its shifted commutator operator. -/

noncomputable section

namespace PeriodicAcoustic.Class20

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

def conjugationCommutator (S : A) : A →L[ℂ] A :=
  (ContinuousLinearMap.mul ℂ A).flip S-ContinuousLinearMap.mul ℂ A S

theorem conjugationCommutator_apply (S X : A) :
    conjugationCommutator S X = X*S-S*X := rfl

theorem norm_conjugationCommutator_le (S : A) :
    ‖conjugationCommutator S‖ ≤ 2*‖S‖ := by
  have hR : ‖(ContinuousLinearMap.mul ℂ A).flip S‖ ≤ ‖S‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun X =>
      (norm_mul_le X S).trans_eq (mul_comm _ _)
  have hL : ‖ContinuousLinearMap.mul ℂ A S‖ ≤ ‖S‖ := ContinuousLinearMap.opNorm_mul_apply_le _ _ _
  exact (norm_sub_le _ _).trans ((add_le_add hR hL).trans_eq (by ring))

private theorem pow_leftMultiply_apply (S : A) (n : ℕ) (X : A) :
    ((ContinuousLinearMap.mul ℂ A S)^n) X = S^n*X := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,ih]
    exact (mul_assoc _ _ _).symm

private theorem pow_rightMultiply_apply (S : A) (n : ℕ) (X : A) :
    (((ContinuousLinearMap.mul ℂ A).flip S)^n) X = X*S^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ,mul_apply_eq_comp,ih]
    exact mul_assoc _ _ _

variable [CompleteSpace A]

private theorem exp_leftMultiply_apply (S X : A) :
    NormedSpace.exp (ContinuousLinearMap.mul ℂ A S) X = NormedSpace.exp S*X := by
  let L := ContinuousLinearMap.mul ℂ A S
  have h₁ := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) L).map
    (ContinuousLinearMap.apply ℂ A X) (ContinuousLinearMap.apply ℂ A X).continuous
  let R := (ContinuousLinearMap.mul ℂ A).flip X
  have h₂ := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) S).map R R.continuous
  change HasSum (fun n : ℕ => (((n.factorial : ℂ)⁻¹) • L^n) X) (NormedSpace.exp L X) at h₁
  change HasSum (fun n : ℕ => (((n.factorial : ℂ)⁻¹) • S^n)*X) (NormedSpace.exp S*X) at h₂
  simp only [L,smul_apply,pow_leftMultiply_apply] at h₁
  simp only [smul_mul_assoc] at h₂
  exact h₁.unique h₂

private theorem exp_rightMultiply_apply (S X : A) :
    NormedSpace.exp ((ContinuousLinearMap.mul ℂ A).flip S) X = X*NormedSpace.exp S := by
  let R := (ContinuousLinearMap.mul ℂ A).flip S
  have h₁ := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) R).map
    (ContinuousLinearMap.apply ℂ A X) (ContinuousLinearMap.apply ℂ A X).continuous
  let L := ContinuousLinearMap.mul ℂ A X
  have h₂ := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) S).map L L.continuous
  change HasSum (fun n : ℕ => (((n.factorial : ℂ)⁻¹) • R^n) X) (NormedSpace.exp R X) at h₁
  change HasSum (fun n : ℕ => X*(((n.factorial : ℂ)⁻¹) • S^n)) (X*NormedSpace.exp S) at h₂
  simp only [R,smul_apply,pow_rightMultiply_apply] at h₁
  simp only [mul_smul_comm] at h₂
  exact h₁.unique h₂

theorem exp_conjugationCommutator_apply (S X : A) :
    NormedSpace.exp (conjugationCommutator S) X = NormedSpace.exp (-S)*X*NormedSpace.exp S := by
  let L := ContinuousLinearMap.mul ℂ A S
  let R := (ContinuousLinearMap.mul ℂ A).flip S
  have hComm : Commute R L := by
    apply ContinuousLinearMap.ext
    intro Y
    exact mul_assoc _ _ _
  let : NormedAlgebra ℚ (A →L[ℂ] A) := NormedAlgebra.restrictScalars ℚ ℂ _
  change NormedSpace.exp (R-L) X = _
  rw [sub_eq_add_neg,NormedSpace.exp_add_of_commute hComm.neg_right,mul_apply_eq_comp]
  change NormedSpace.exp ((ContinuousLinearMap.mul ℂ A).flip S)
    (NormedSpace.exp (-(ContinuousLinearMap.mul ℂ A S)) X) = _
  rw [exp_rightMultiply_apply,← map_neg,exp_leftMultiply_apply]

theorem hasSum_exponential_conjugation (S X : A) :
    HasSum (fun j : ℕ => ((j.factorial : ℂ)⁻¹) • (((conjugationCommutator S)^j) X))
      (NormedSpace.exp (-S)*X*NormedSpace.exp S) := by
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (conjugationCommutator S)).map
    (ContinuousLinearMap.apply ℂ A X) (ContinuousLinearMap.apply ℂ A X).continuous
  change HasSum (fun j : ℕ => (((j.factorial : ℂ)⁻¹) • (conjugationCommutator S)^j) X)
    (NormedSpace.exp (conjugationCommutator S) X) at h
  simpa only [smul_apply,exp_conjugationCommutator_apply] using h

end PeriodicAcoustic.Class20
