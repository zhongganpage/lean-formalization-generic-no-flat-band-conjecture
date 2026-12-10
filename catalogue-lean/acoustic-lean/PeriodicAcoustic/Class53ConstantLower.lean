import PeriodicAcoustic.Class53CoerciveComparisons
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! The positive constant remnant of the exact residual-square completion
supplies the quantitative coefficient bound used by the graph inverse. -/

noncomputable section

open Matrix
open scoped BigOperators ComplexConjugate ComplexOrder Matrix

namespace PeriodicAcoustic.Class53

theorem constantMatrixLower_of_posSemidef_sub (C : MaterialMatrix) (a : ℝ)
    (hC : (C-a • (1 : MaterialMatrix)).PosSemidef) : ConstantMatrixLower C a := by
  intro v
  have hNorm : (star v ⬝ᵥ v).re = ∑ i, ‖v i‖^2 := by
    simp only [dotProduct,Pi.star_apply,Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self,Complex.re_sum,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  have hPos : (0 : ℂ) ≤ star v ⬝ᵥ ((C-a • (1 : MaterialMatrix)) *ᵥ v) :=
    hC.dotProduct_mulVec_nonneg v
  have hReal := (Complex.nonneg_iff.mp hPos).1
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_sub,dotProduct_smul,
    Complex.sub_re,Complex.smul_re,smul_eq_mul,hNorm] at hReal
  exact sub_nonneg.mp hReal

theorem constantMatrixLower_of_posDef_sub (C : MaterialMatrix) (a : ℝ)
    (hC : (C-a • (1 : MaterialMatrix)).PosDef) : ConstantMatrixLower C a :=
  constantMatrixLower_of_posSemidef_sub C a hC.posSemidef

end PeriodicAcoustic.Class53
