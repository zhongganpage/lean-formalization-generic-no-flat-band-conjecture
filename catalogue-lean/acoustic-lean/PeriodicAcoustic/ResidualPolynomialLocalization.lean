import Mathlib.MeasureTheory.Integral.PeakFunction
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Analysis.Normed.Group.Constructions

/-! Scalar phase polynomials can localize any strictly negative continuous
residual contrast. Powers of a quadratic suffice, so the trial columns
can be kept fixed before multiplication by a phase polynomial. -/

open Set Filter MeasureTheory MeasureTheory.Measure
open scoped BigOperators Topology

namespace PeriodicAcoustic

variable {ι : Type*}

/-- A scalar polynomial multiplier detects a strict local negative value.
The measure must give positive mass to open sets. The hypothesis on `x`
also permits boundary points which are approached from the interior. -/
theorem exists_phasePolynomial_weighted_integral_neg [Fintype ι] (μ : Measure (ι → ℝ))
    [IsLocallyFiniteMeasure μ] [IsOpenPosMeasure μ] {K : Set (ι → ℝ)} (hK : IsCompact K)
    {g : (ι → ℝ) → ℝ} (hg : ContinuousOn g K) {x : ι → ℝ}
    (hx : x ∈ closure (interior K)) (hneg : g x < 0) :
    ∃ p : MvPolynomial ι ℝ, (∫ y in K, (MvPolynomial.eval y p)^2 * g y ∂μ) < 0 := by
  classical
  let d (y : ι → ℝ) : ℝ := ∑ i, (y i - x i)^2
  have hdCont : Continuous d :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).sub continuous_const).pow 2
  obtain ⟨M, hM⟩ := hK.bddAbove_image hdCont.continuousOn
  have hxK : x ∈ K := closure_minimal interior_subset hK.isClosed hx
  have hupper (y : ι → ℝ) (hy : y ∈ K) : d y ≤ M := hM (mem_image_of_mem _ hy)
  have hdx : d x = 0 := by simp [d]
  have hdpos (y : ι → ℝ) (hy : y ≠ x) : 0 < d y := by
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
      by_contra! he
      exact hy (funext he)
    exact (sq_pos_of_ne_zero (sub_ne_zero.mpr hi)).trans_le
      (Finset.single_le_sum (f := fun j => (y j-x j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  let b : MvPolynomial ι ℝ := MvPolynomial.C (M+1) -
    ∑ i, (MvPolynomial.X i - MvPolynomial.C (x i))^2
  have hb (y : ι → ℝ) : MvPolynomial.eval y b = M+1-d y := by simp [b,d]
  have hbpos (y : ι → ℝ) (hy : y ∈ K) : 0 < MvPolynomial.eval y b := by
    rw [hb]
    linarith [hupper y hy]
  let c (y : ι → ℝ) := (MvPolynomial.eval y b)^2
  have hc : ContinuousOn c K := (b.continuous_eval.pow 2).continuousOn
  have hcMax (y : ι → ℝ) (hy : y ∈ K) (hyx : y ≠ x) : c y < c x := by
    refine (sq_lt_sq₀ (hbpos y hy).le (hbpos x hxK).le).2 ?_
    rw [hb, hb, hdx]
    linarith [hdpos y hyx]
  have hcn (y : ι → ℝ) (_hy : y ∈ K) : 0 ≤ c y := sq_nonneg _
  have hcx : 0 < c x := sq_pos_of_pos (hbpos x hxK)
  have hlim := tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_continuousOn
    (μ := μ) hK hc hcMax hcn hcx hx hg
  obtain ⟨n, hn⟩ := ((tendsto_order.mp hlim).2 0 hneg).exists
  simp only [smul_eq_mul] at hn
  have hmass : 0 ≤ ∫ y in K, c y ^ n ∂μ :=
    setIntegral_nonneg hK.measurableSet fun y hy => pow_nonneg (hcn y hy) n
  have hn' : (∫ y in K, c y ^ n * g y ∂μ) < 0 := by
    by_contra! hn'
    exact (not_lt_of_ge (mul_nonneg (inv_nonneg.mpr hmass) hn')) hn
  refine ⟨b^n, ?_⟩
  simpa only [c, MvPolynomial.eval_pow, ← pow_mul, Nat.mul_comm n 2] using hn'

/-- If the phase contrast is nonnegative on the window, multiplication
by a real polynomial preserves nonnegativity of the integrated test. -/
theorem phasePolynomial_weighted_integral_nonneg (μ : Measure (ι → ℝ)) {K : Set (ι → ℝ)}
    (hK : MeasurableSet K) {g : (ι → ℝ) → ℝ} (hg : ∀ y ∈ K, 0 ≤ g y)
    (p : MvPolynomial ι ℝ) : 0 ≤ ∫ y in K, (MvPolynomial.eval y p)^2 * g y ∂μ :=
  setIntegral_nonneg hK fun y hy => mul_nonneg (sq_nonneg _) (hg y hy)

/-- Express the integrated residual contrast as the difference of its
weighted residual and weighted mass terms. -/
theorem phasePolynomial_residual_contrast [Fintype ι] (μ : Measure (ι → ℝ)) [IsLocallyFiniteMeasure μ]
    {K : Set (ι → ℝ)} (hK : IsCompact K) {f : (ι → ℝ) → ℝ} (hf : ContinuousOn f K)
    (η : ℝ) (p : MvPolynomial ι ℝ) :
    (∫ y in K, (MvPolynomial.eval y p)^2 * (f y - η) ∂μ) =
      (∫ y in K, (MvPolynomial.eval y p)^2 * f y ∂μ) - η * (∫ y in K, (MvPolynomial.eval y p)^2 ∂μ) := by
  let w (y : ι → ℝ) := (MvPolynomial.eval y p)^2
  have hw : ContinuousOn w K := (p.continuous_eval.pow 2).continuousOn
  have h₁ : IntegrableOn (fun y => w y * f y) K μ := (hw.mul hf).integrableOn_compact hK
  have h₂ : IntegrableOn (fun y => w y * η) K μ := (hw.mul continuousOn_const).integrableOn_compact hK
  change (∫ y in K, w y * (f y - η) ∂μ) = (∫ y in K, w y * f y ∂μ) - η * (∫ y in K, w y ∂μ)
  simp_rw [mul_sub]
  rw [integral_sub h₁ h₂, integral_mul_const, mul_comm _ η]

end PeriodicAcoustic
