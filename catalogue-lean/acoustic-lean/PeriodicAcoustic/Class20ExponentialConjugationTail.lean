import PeriodicAcoustic.Class20ExponentialConjugation

/-! The omitted global Lie terms have a uniform geometric majorant
in the truncation order. -/

noncomputable section

open scoped BigOperators

namespace PeriodicAcoustic.Class20

theorem expSeries_tail_le_exp_div_two_pow (x : ℝ) (hx : 0 ≤ x) (N : ℕ) :
    (∑' j : ℕ, x^(j+N)/((j+N).factorial : ℝ)) ≤ Real.exp (2*x)/(2 : ℝ)^N := by
  let f (j : ℕ) := x^j/(j.factorial : ℝ)
  let g (j : ℕ) := (2*x)^j/(j.factorial : ℝ)
  have hf : Summable f := NormedSpace.expSeries_div_summable x
  have hg : HasSum g (Real.exp (2*x)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (2*x)
  have hg₀ (j : ℕ) : 0 ≤ g j := by dsimp only [g]; positivity
  have hp : 0 < (2 : ℝ)^N := by positivity
  have hTerm (j : ℕ) : f (j+N) ≤ g (j+N)/(2 : ℝ)^N := by
    let n := j+N
    apply (le_div_iff₀ hp).mpr
    change x^n/(n.factorial : ℝ)*(2 : ℝ)^N ≤ (2*x)^n/(n.factorial : ℝ)
    calc
      _ = (2 : ℝ)^N*(x^n/(n.factorial : ℝ)) := mul_comm _ _
      _ ≤ (2 : ℝ)^n*(x^n/(n.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _)) (by positivity)
      _ = _ := by rw [mul_pow]; ring
  have hfTail : Summable (fun j => f (j+N)) := (summable_nat_add_iff N).mpr hf
  have hgTail : Summable (fun j => g (j+N)) := (summable_nat_add_iff N).mpr hg.summable
  have hgTailLe : (∑' j : ℕ, g (j+N)) ≤ Real.exp (2*x) := by
    rw [← hg.tsum_eq,← hg.summable.sum_add_tsum_nat_add N]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => hg₀ j)
  calc
    _ ≤ ∑' j, g (j+N)/(2 : ℝ)^N := hfTail.tsum_le_tsum hTerm (hgTail.div_const _)
    _ = (∑' j : ℕ, g (j+N))/(2 : ℝ)^N := by rw [tsum_div_const]
    _ ≤ _ := div_le_div_of_nonneg_right hgTailLe hp.le

variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℂ A] [CompleteSpace A] [Nontrivial A]

omit [NormOneClass A] in
theorem norm_exponentialConjugation_sub_truncation_le (S X : A) (N : ℕ) :
    ‖NormedSpace.exp (-S)*X*NormedSpace.exp S -
      ∑ j ∈ Finset.range N, ((j.factorial : ℂ)⁻¹) • (((conjugationCommutator S)^j) X)‖ ≤
      ‖X‖*Real.exp (4*‖S‖)/(2 : ℝ)^N := by
  let e (j : ℕ) : A := ((j.factorial : ℂ)⁻¹) • (((conjugationCommutator S)^j) X)
  let x := 2*‖S‖
  let g (j : ℕ) := x^j/(j.factorial : ℝ)
  have hx : 0 ≤ x := by dsimp only [x]; positivity
  have he : HasSum e (NormedSpace.exp (-S)*X*NormedSpace.exp S) := hasSum_exponential_conjugation S X
  have hG : Summable (fun j => g (j+N)) := (summable_nat_add_iff N).mpr (NormedSpace.expSeries_div_summable x)
  have hCoeff (j : ℕ) : ‖e j‖ ≤ ‖X‖*g j := by
    simp only [e,g,norm_smul,norm_inv,Complex.norm_natCast,div_eq_mul_inv]
    calc
      _ ≤ (j.factorial : ℝ)⁻¹*(‖(conjugationCommutator S)^j‖*‖X‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (by positivity)
      _ ≤ (j.factorial : ℝ)⁻¹*(x^j*‖X‖) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right ((norm_pow_le _ _).trans
          (pow_le_pow_left₀ (norm_nonneg _) (norm_conjugationCommutator_le S) _)) (norm_nonneg _)
      _ = _ := by ring
  have hSum : Summable (fun j => ‖e (j+N)‖) :=
    (hG.mul_left ‖X‖).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => hCoeff _)
  have hEq : NormedSpace.exp (-S)*X*NormedSpace.exp S - ∑ j ∈ Finset.range N, e j =
      ∑' j : ℕ, e (j+N) := by
    rw [← he.tsum_eq,← he.summable.sum_add_tsum_nat_add N]
    abel
  change ‖NormedSpace.exp (-S)*X*NormedSpace.exp S - ∑ j ∈ Finset.range N, e j‖ ≤ _
  rw [hEq]
  calc
    _ ≤ ∑' j, ‖e (j+N)‖ := norm_tsum_le_tsum_norm hSum
    _ ≤ ∑' j, ‖X‖*g (j+N) := hSum.tsum_le_tsum (fun _ => hCoeff _) (hG.mul_left _)
    _ = ‖X‖*(∑' j, g (j+N)) := by rw [tsum_mul_left]
    _ ≤ ‖X‖*(Real.exp (2*x)/(2 : ℝ)^N) :=
      mul_le_mul_of_nonneg_left (expSeries_tail_le_exp_div_two_pow x hx N) (norm_nonneg _)
    _ = _ := by dsimp only [x]; ring_nf

end PeriodicAcoustic.Class20
