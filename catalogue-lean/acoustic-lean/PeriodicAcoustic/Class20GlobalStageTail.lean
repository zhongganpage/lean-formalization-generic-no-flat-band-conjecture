import PeriodicAcoustic.Class20ExponentialConjugationTail
import PeriodicAcoustic.Class20RightNeumannTail

/-! A global truncated Lie and Neumann stage differs from the exact
normal-form stage by an exponentially small geometric tail. -/

noncomputable section

open scoped BigOperators

namespace PeriodicAcoustic.Class20

variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℂ A] [CompleteSpace A] [Nontrivial A]

def conjugationPolynomial (S X : A) (N : ℕ) : A :=
  ∑ j ∈ Finset.range (N+1), ((j.factorial : ℂ)⁻¹) • (((conjugationCommutator S)^j) X)

omit [NormOneClass A] [CompleteSpace A] in
theorem norm_conjugationPolynomial_le (S X : A) (N : ℕ) :
    ‖conjugationPolynomial S X N‖ ≤ ‖X‖*Real.exp (2*‖S‖) := by
  let c := 2*‖S‖
  let a (j : ℕ) := c^j/(j.factorial : ℝ)
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hSum : HasSum a (Real.exp c) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp c
  have hBound (j : ℕ) :
      ‖((j.factorial : ℂ)⁻¹) • (((conjugationCommutator S)^j) X)‖ ≤ ‖X‖*a j := by
    simp only [a,norm_smul,norm_inv,Complex.norm_natCast,div_eq_mul_inv]
    calc
      _ ≤ (j.factorial : ℝ)⁻¹*(‖(conjugationCommutator S)^j‖*‖X‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (by positivity)
      _ ≤ (j.factorial : ℝ)⁻¹*(c^j*‖X‖) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right ((norm_pow_le _ _).trans
          (pow_le_pow_left₀ (norm_nonneg _) (norm_conjugationCommutator_le S) _)) (norm_nonneg _)
      _ = _ := by ring
  unfold conjugationPolynomial
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range (N+1), ‖X‖*a j := Finset.sum_le_sum fun j _ => hBound j
    _ ≤ ∑' j, ‖X‖*a j :=
      (hSum.summable.mul_left ‖X‖).sum_le_tsum _ (fun _ _ => by dsimp only [a]; positivity)
    _ = _ := by rw [tsum_mul_left,hSum.tsum_eq]

theorem norm_exactStage_sub_global_polynomial_le
    (S X T : A) (hT : ‖T‖ ≤ 1/2) (N : ℕ) :
    ‖(NormedSpace.exp (-S)*X*NormedSpace.exp S)*stageRightInverse T -
      conjugationPolynomial S X N*rightNeumannPolynomial T N‖ ≤
      4*‖X‖*Real.exp (4*‖S‖)/(2 : ℝ)^(N+1) := by
  let D := NormedSpace.exp (-S)*X*NormedSpace.exp S
  let P := conjugationPolynomial S X N
  let J := stageRightInverse T
  let R := rightNeumannPolynomial T N
  have hD : ‖D-P‖ ≤ ‖X‖*Real.exp (4*‖S‖)/(2 : ℝ)^(N+1) :=
    norm_exponentialConjugation_sub_truncation_le S X (N+1)
  have hP : ‖P‖ ≤ ‖X‖*Real.exp (2*‖S‖) := norm_conjugationPolynomial_le S X N
  have hJ : ‖J‖ ≤ 2 := norm_stageRightInverse_le_two T hT
  have hJR : ‖J-R‖ ≤ 2/(2 : ℝ)^(N+1) := norm_stageRightInverse_sub_polynomial_le_dyadic T hT N
  have hE : Real.exp (2*‖S‖) ≤ Real.exp (4*‖S‖) :=
    Real.exp_le_exp.mpr (by linarith only [norm_nonneg S])
  have hDen : 0 < (2 : ℝ)^(N+1) := by positivity
  have hRhs : 0 ≤ ‖X‖*Real.exp (4*‖S‖)/(2 : ℝ)^(N+1) := by positivity
  change ‖D*J-P*R‖ ≤ _
  rw [show D*J-P*R = (D-P)*J+P*(J-R) by noncomm_ring]
  calc
    _ ≤ ‖(D-P)*J‖+‖P*(J-R)‖ := norm_add_le _ _
    _ ≤ ‖X‖*Real.exp (4*‖S‖)/(2 : ℝ)^(N+1)*2 + (‖X‖*Real.exp (2*‖S‖))*(2/(2 : ℝ)^(N+1)) :=
      add_le_add ((norm_mul_le _ _).trans (mul_le_mul hD hJ (norm_nonneg _) hRhs))
        ((norm_mul_le _ _).trans (mul_le_mul hP hJR (norm_nonneg _) (by positivity)))
    _ ≤ ‖X‖*Real.exp (4*‖S‖)/(2 : ℝ)^(N+1)*2 + (‖X‖*Real.exp (4*‖S‖))*(2/(2 : ℝ)^(N+1)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE (norm_nonneg _))
        (div_nonneg zero_le_two hDen.le))
    _ = _ := by ring

end PeriodicAcoustic.Class20