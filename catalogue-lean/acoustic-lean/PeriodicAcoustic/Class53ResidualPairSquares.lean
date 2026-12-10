import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! An exact positive square for a conjugate pair of residual Fourier
coefficients, with its constant cost measured in operator norm. -/

noncomputable section

open Matrix
open scoped BigOperators ComplexConjugate ComplexOrder Matrix Matrix.Norms.L2Operator

namespace PeriodicAcoustic.Class53

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The two-term square factor with unit Fourier character z. -/
def residualPairFactor (t : ℝ) (R : Matrix n n ℂ) (z : ℂ) : Matrix n n ℂ :=
  t • (1 : Matrix n n ℂ)+z • R

/-- The constant matrix contributed by the completed square. -/
def residualPairConstant (t : ℝ) (R : Matrix n n ℂ) : Matrix n n ℂ :=
  t • (1 : Matrix n n ℂ)+t⁻¹ • (Rᴴ*R)

/-- Completion of a conjugate residual pair as a positive weighted square. -/
theorem residualPair_square_identity (t : ℝ) (ht : t ≠ 0)
    (R : Matrix n n ℂ) (z : ℂ) (hz : conj z*z = 1) :
    t⁻¹ • ((residualPairFactor t R z)ᴴ*residualPairFactor t R z) =
      residualPairConstant t R + z • R + conj z • Rᴴ := by
  have hInv : ((t⁻¹ : ℝ) : ℂ)*(t : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ ht, Complex.ofReal_one]
  have hReal : conj (t : ℂ) = (t : ℂ) := Complex.conj_ofReal t
  have hz' : z*conj z = 1 := by rw [mul_comm, hz]
  simp only [residualPairFactor, residualPairConstant, RCLike.real_smul_eq_coe_smul (K := ℂ),
    RCLike.ofReal_eq_complex_ofReal, conjTranspose_add, conjTranspose_smul, conjTranspose_one,
    Complex.star_def, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
    one_mul, mul_one, smul_add, smul_smul]
  rw [hReal]
  rw [show ((t⁻¹ : ℝ) : ℂ)*((t : ℂ)*(t : ℂ)) = (t : ℂ) by rw [← mul_assoc, hInv, one_mul]]
  rw [show ((t⁻¹ : ℝ) : ℂ)*((t : ℂ)*conj z) = conj z by rw [← mul_assoc, hInv, one_mul]]
  rw [show ((t⁻¹ : ℝ) : ℂ)*(z*(t : ℂ)) = z by
    rw [mul_comm z (t : ℂ), ← mul_assoc, hInv, one_mul]]
  rw [hz', mul_one]
  abel

theorem residualPair_square_posSemidef (t : ℝ) (ht : 0 < t)
    (R : Matrix n n ℂ) (z : ℂ) :
    (t⁻¹ • ((residualPairFactor t R z)ᴴ*residualPairFactor t R z)).PosSemidef :=
  (posSemidef_conjTranspose_mul_self (residualPairFactor t R z)).smul (inv_nonneg.mpr ht.le)

theorem residualPairConstant_isHermitian (t : ℝ) (ht : 0 < t) (R : Matrix n n ℂ) :
    (residualPairConstant t R).IsHermitian := by
  exact (isHermitian_one.smul (.of_nonneg ht.le)).add
    ((posSemidef_conjTranspose_mul_self R).isHermitian.smul (.of_nonneg (inv_nonneg.mpr ht.le)))

/-- The exact operator norm estimate for the positive constant term of
one residual pair. -/
theorem residualPairConstant_norm_le (t : ℝ) (ht : 0 < t) (R : Matrix n n ℂ) :
    ‖residualPairConstant t R‖ ≤ t+‖R‖^2/t := by
  have hOne : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
    rw [Matrix.cstar_norm_def, map_one]
    exact ContinuousLinearMap.norm_id_le
  unfold residualPairConstant
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.le,
    Real.norm_of_nonneg (inv_nonneg.mpr ht.le), Matrix.l2_opNorm_conjTranspose_mul_self]
  have h := mul_le_mul_of_nonneg_left hOne ht.le
  rw [mul_one] at h
  rw [div_eq_mul_inv, pow_two, mul_comm (‖R‖*‖R‖)]
  exact add_le_add_left h _

theorem residualPairConstant_norm_le_twice (t : ℝ) (ht : 0 < t) (R : Matrix n n ℂ)
    (hR : ‖R‖ ≤ t) : ‖residualPairConstant t R‖ ≤ 2*t := by
  have hsq := (sq_le_sq₀ (norm_nonneg R) ht.le).mpr hR
  have h : ‖R‖^2/t ≤ t := (div_le_iff₀ ht).mpr (by simpa only [pow_two] using hsq)
  linarith only [residualPairConstant_norm_le t ht R, h]

/-- A scalar identity plus a Hermitian error of smaller operator norm
is positive definite. -/
theorem scalar_add_posDef_of_operator_norm_lt (a : ℝ) (Q : Matrix n n ℂ)
    (hQ : Q.IsHermitian) (hNorm : ‖Q‖ < a) :
    (a • (1 : Matrix n n ℂ)+Q).PosDef := by
  have ha : 0 < a := (norm_nonneg _).trans_lt hNorm
  let C := a • (1 : Matrix n n ℂ)+Q
  have hC : C.IsHermitian := (isHermitian_one.smul (.of_nonneg ha.le)).add hQ
  apply hC.posDef_iff_eigenvalues_pos.mpr
  intro j
  let v := hC.eigenvectorBasis j
  let μ := hC.eigenvalues j
  have hv : ‖v‖ = 1 := hC.eigenvectorBasis.orthonormal.norm_eq_one j
  have hEig : a • v.ofLp+Q *ᵥ v.ofLp = μ • v.ofLp := by
    simpa only [C, v, μ, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using
      hC.mulVec_eigenvectorBasis j
  have hQv : Q *ᵥ v.ofLp = (μ-a) • v.ofLp := by
    rw [sub_smul]
    exact eq_sub_of_add_eq (by simpa only [add_comm] using hEig)
  have h := Q.l2_opNorm_mulVec v
  change ‖(EuclideanSpace.equiv n ℂ).symm (Q *ᵥ v.ofLp)‖ ≤ ‖Q‖*‖v‖ at h
  rw [hQv] at h
  change ‖(μ-a) • v‖ ≤ ‖Q‖*‖v‖ at h
  simp only [norm_smul, Real.norm_eq_abs, hv, mul_one] at h
  have hLower := (abs_le.mp h).1
  linarith only [hLower, hNorm]

/-- The remainder after paying the constants of all added residual squares. -/
def residualConstantRemnant {ι : Type*} [Fintype ι] (a : ℝ) (R0 : Matrix n n ℂ)
    (R : ι → Matrix n n ℂ) (t : ι → ℝ) : Matrix n n ℂ :=
  a • (1 : Matrix n n ℂ)+R0-∑ j, residualPairConstant (t j) (R j)

/-- The residual operator norm budget leaves a strictly positive
constant matrix after the completion of every nonzero pair. -/
theorem residualConstantRemnant_posDef {ι : Type*} [Fintype ι] (a : ℝ)
    (R0 : Matrix n n ℂ) (R : ι → Matrix n n ℂ) (t : ι → ℝ)
    (hR0 : R0.IsHermitian) (ht : ∀ j, 0 < t j)
    (hSmall : ‖R0‖+∑ j, (t j+‖R j‖^2/t j) < a) :
    (residualConstantRemnant a R0 R t).PosDef := by
  let Q := R0-∑ j, residualPairConstant (t j) (R j)
  have hSum : (∑ j, residualPairConstant (t j) (R j)).IsHermitian := by
    classical
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | @insert j s hjs ih =>
      rw [Finset.sum_insert hjs]
      exact (residualPairConstant_isHermitian (t j) (ht j) (R j)).add ih
  have hQ : Q.IsHermitian := hR0.sub hSum
  have hNorm : ‖Q‖ < a := by
    refine (norm_sub_le _ _).trans_lt (lt_of_le_of_lt ?_ hSmall)
    apply add_le_add_right
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => residualPairConstant_norm_le _ (ht j) _)
  unfold residualConstantRemnant
  rw [add_sub_assoc]
  exact scalar_add_posDef_of_operator_norm_lt a Q hQ hNorm

end PeriodicAcoustic.Class53
