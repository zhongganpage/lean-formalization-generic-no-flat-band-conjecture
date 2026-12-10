import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Linarith

/-! Spectral normalization of a positive matrix to the contraction used
by the finite binomial construction. -/

noncomputable section

open Matrix Unitary
open scoped Matrix Matrix.Norms.L2Operator

namespace PeriodicAcoustic.Class53

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A spectral interval [a,b] with a>0 becomes a strict operator-norm
contraction after subtracting the identity from A/b. -/
theorem scaled_sub_one_operatorNorm_le (A : Matrix n n ℂ) (hA : A.IsHermitian)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hLow : ∀ i, a ≤ hA.eigenvalues i) (hHigh : ∀ i, hA.eigenvalues i ≤ b) :
    ‖(b : ℂ)⁻¹ • A-(1 : Matrix n n ℂ)‖ ≤ 1-a/b := by
  have hb : 0 < b := ha.trans_le hab
  have hq : 0 ≤ 1-a/b := sub_nonneg.mpr ((div_le_iff₀ hb).mpr (by simpa only [one_mul] using hab))
  let e := conjStarAlgAut ℂ _ hA.eigenvectorUnitary
  let D : Matrix n n ℂ := diagonal (RCLike.ofReal ∘ hA.eigenvalues)
  let f : n → ℂ := fun i => ((hA.eigenvalues i/b-1 : ℝ) : ℂ)
  have hSpec : A = e D := hA.spectral_theorem
  have hDiag : (b : ℂ)⁻¹ • D-(1 : Matrix n n ℂ) = diagonal f := by
    ext i j
    by_cases h : i = j
    · subst j
      simp only [D, f, Matrix.diagonal_apply_eq, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal,
        Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, Complex.ofReal_sub,
        Complex.ofReal_div, Complex.ofReal_one]
      rw [div_eq_mul_inv, mul_comm]
    · simp [D, h, f]
  have hShift : (b : ℂ)⁻¹ • A-(1 : Matrix n n ℂ) = e (diagonal f) := by
    rw [hSpec, ← hDiag, map_sub, map_smul, map_one]
  rw [hShift, StarAlgEquiv.norm_map, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hq]
  intro i
  have hHi : hA.eigenvalues i/b ≤ 1 := (div_le_iff₀ hb).mpr (by simpa only [one_mul] using hHigh i)
  have hLo := div_le_div_of_nonneg_right (hLow i) hb.le
  rw [show f i = ((hA.eigenvalues i/b-1 : ℝ) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hHi)]
  linarith only [hLo]

end PeriodicAcoustic.Class53
