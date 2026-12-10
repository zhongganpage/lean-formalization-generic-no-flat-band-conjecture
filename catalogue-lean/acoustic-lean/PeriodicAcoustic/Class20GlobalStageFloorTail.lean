import PeriodicAcoustic.Class20GlobalStageTail
import PeriodicAcoustic.Class20LieFloorCutoff

/-! The floor cutoff from the real collar gives the physical
exponential bound for the combined global Lie and Neumann tail. -/

noncomputable section

namespace PeriodicAcoustic.Class20

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H] [Nontrivial H]

theorem norm_exactNormalFormStage_sub_polynomial_le_at_floor
    (A S T : H →L[ℂ] H) (h K C a : ℝ)
    (hh : 0 < h) (hK : 0 < K) (hC : 0 < C)
    (hS : ‖S‖ ≤ a*Real.log 2/(8*C*K)) (hT : ‖T‖ ≤ 1/2) :
    let N := ⌊a/(C*h*K)⌋₊
    let X : H →L[ℂ] H := (h : ℂ)⁻¹ • S
    ‖exactNormalFormStage A S T h-conjugationPolynomial X A N*rightNeumannPolynomial T N‖ ≤
      4*‖A‖*Real.exp (-(a*Real.log 2/(2*C*h*K))) := by
  intro N X
  have hX : ‖X‖ = ‖S‖/h := by
    simp only [X,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh,div_eq_mul_inv]
    ring
  have hGlobal := norm_exactStage_sub_global_polynomial_le X A T hT N
  change ‖exactNormalFormStage A S T h-conjugationPolynomial X A N*rightNeumannPolynomial T N‖ ≤
    4*‖A‖*Real.exp (4*‖X‖)/(2 : ℝ)^(N+1) at hGlobal
  rw [hX,mul_div_assoc,← mul_div_assoc 4] at hGlobal
  exact hGlobal.trans (mul_le_mul_of_nonneg_left
    (lie_exponential_tail_below_stage_margin h K C a ‖S‖ hh hK hC hS)
    (mul_nonneg (by norm_num) (norm_nonneg _)))

end PeriodicAcoustic.Class20