import PeriodicAcoustic.Class37AxialLagEnvelope
import PeriodicAcoustic.Class37OuterAxialWeights
import Mathlib.Analysis.PSeries

/-! Control of actual axial blocks by axial derivatives alone. In
particular no angular Fourier norm enters this envelope. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus ContinuousLinearMap
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class37

open Class43

attribute [local instance] circleHaarMeasureSpace

theorem smooth_iterate_scalarMomentum_zero {f : Cell → ℂ} (hf : SmoothPeriodicScalar f) (p : ℕ) :
    SmoothPeriodicScalar ((scalarMomentum 0)^[p] f) := by
  induction p with
  | zero => exact hf
  | succ p ih =>
    rw [Function.iterate_succ_apply']
    exact smooth_scalarMomentum ih 0

private theorem fourier_iterate_scalarMomentum_zero {f : Cell → ℂ} (hf : SmoothPeriodicScalar f)
    (p : ℕ) (n : Index) :
    mFourierCoeff ((scalarMomentum 0)^[p] f) n =
      ((axialLabelMomentum (n 0) : ℂ)^p) * mFourierCoeff f n := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Function.iterate_succ_apply',fourier_scalarMomentum (smooth_iterate_scalarMomentum_zero hf p) 0,
      scalarDCoeff,ih,pow_succ,axialLabelMomentum]
    ring

private theorem inner_smoothL2Mul_hasSum (f : Cell → ℂ) (hf : SmoothPeriodicScalar f) (v u : CellL2) :
    HasSum (fun n : Index => mFourierCoeff f n * inner ℂ v (characterL2Mul n u))
      (inner ℂ v (smoothL2Mul f hf u)) := by
  have hnorm : Summable (fun n : Index => ‖mFourierCoeff f n‖) := by
    simpa only [pow_zero,one_mul] using summable_fourierCoeff_axial_moment hf 0
  have h := hasSum_fourierScalarL2Mul (⟨f,hf.continuous⟩ : C(Cell,ℂ)) hnorm.of_norm
  let L := (innerSL ℂ v).comp (ContinuousLinearMap.apply ℂ CellL2 u)
  have hl := L.hasSum h
  change HasSum (fun n : Index => L (mFourierCoeff f n • characterL2Mul n)) (L (smoothL2Mul f hf)) at hl
  simpa only [L,ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply,smul_apply,
    innerSL_apply_apply,inner_smul_right,smul_eq_mul] using hl

private theorem inner_character_eq_zero_of_axial_lag_ne (k : Index) {r m : ℤ} {v u : CellL2}
    (hv : AxialL2SupportedOn {r} v) (hu : AxialL2SupportedOn {m} u) (hk : k 0 ≠ r-m) :
    inner ℂ v (characterL2Mul k u) = 0 := by
  have hu' : AxialL2SupportedOn {m+k 0} (characterL2Mul k u) := by
    intro n hn
    rw [characterL2Mul_coeff]
    apply hu
    intro h
    apply hn
    change n 0 - k 0 = m at h
    change n 0 = m + k 0
    omega
  apply inner_eq_zero_of_disjoint_axialSupport _ hv hu'
  rw [Set.disjoint_singleton]
  omega

/-- Between single axial labels, applying an axial derivative to the
symbol multiplies the exact block by the corresponding lag momentum. -/
theorem inner_smoothL2Mul_iterated_axialMomentum
    (f : Cell → ℂ) (hf : SmoothPeriodicScalar f) (p : ℕ) (r m : ℤ) {v u : CellL2}
    (hv : AxialL2SupportedOn {r} v) (hu : AxialL2SupportedOn {m} u) :
    inner ℂ v (smoothL2Mul ((scalarMomentum 0)^[p] f) (smooth_iterate_scalarMomentum_zero hf p) u) =
      ((axialLabelMomentum (r-m) : ℂ)^p) * inner ℂ v (smoothL2Mul f hf u) := by
  rw [← (inner_smoothL2Mul_hasSum _ (smooth_iterate_scalarMomentum_zero hf p) v u).tsum_eq,
    ← (inner_smoothL2Mul_hasSum f hf v u).tsum_eq,← tsum_mul_left]
  apply tsum_congr
  intro k
  rw [fourier_iterate_scalarMomentum_zero hf p k]
  by_cases hk : k 0 = r-m
  · rw [hk,mul_assoc]
  · simp only [inner_character_eq_zero_of_axial_lag_ne k hv hu hk,mul_zero]

private theorem norm_inner_smoothL2Mul_le (f : Cell → ℂ) (hf : SmoothPeriodicScalar f)
    {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) (v u : CellL2) :
    ‖inner ℂ v (smoothL2Mul f hf u)‖ ≤ C*‖v‖*‖u‖ := by
  have h : ‖smoothL2Mul f hf u‖ ≤ C*‖u‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [continuousScalarL2Mul_ae ⟨f,hf.continuous⟩ u] with x hx
    change smoothL2Mul f hf u x = f x * u x at hx
    rw [hx,norm_mul]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
  exact (norm_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left h (norm_nonneg v)).trans_eq (by ring))

/-- The zero lag is controlled by the symbol itself and every nonzero
lag by the fourth axial derivative divided by the fourth power of its
physical momentum. -/
def axialDerivativeEnvelope (C₀ C₄ : ℝ) (j : ℤ) : ℝ :=
  if j = 0 then C₀ else C₄ / |axialLabelMomentum j|^4

theorem axialDerivativeEnvelope_nonneg {C₀ C₄ : ℝ} (h₀ : 0 ≤ C₀) (h₄ : 0 ≤ C₄) (j : ℤ) :
    0 ≤ axialDerivativeEnvelope C₀ C₄ j := by
  unfold axialDerivativeEnvelope
  split_ifs
  · exact h₀
  · exact div_nonneg h₄ (by positivity)

/-- The physical block has a majorant depending only on uniform bounds
of the scalar profile and its fourth axial derivative. -/
theorem axialProfileMultiplier_inner_le_axialDerivativeEnvelope
    (α : Cell → ℝ) (hα : Continuous α) (hs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    {C₀ C₄ : ℝ} (h₀ : ∀ x, |α x| ≤ C₀)
    (h₄ : ∀ x, ‖((scalarMomentum 0)^[4] (fun y => (α y : ℂ))) x‖ ≤ C₄)
    (r m : ℤ) {v u : CellL2} (hv : AxialL2SupportedOn {r} v) (hu : AxialL2SupportedOn {m} u) :
    ‖inner ℂ v (axialProfileMultiplier α hα u)‖ ≤ axialDerivativeEnvelope C₀ C₄ (r-m)*‖v‖*‖u‖ := by
  let f := fun x => (α x : ℂ)
  rw [axialProfileMultiplier_eq_smooth α hα hs,axialDerivativeEnvelope]
  change ‖inner ℂ v (smoothL2Mul f hs u)‖ ≤
    (if r-m = 0 then C₀ else C₄ / |axialLabelMomentum (r-m)|^4)*‖v‖*‖u‖
  by_cases h : r-m = 0
  · rw [ite_eq_left h]
    exact norm_inner_smoothL2Mul_le f hs
      (fun x => by simpa only [f,Complex.norm_real,Real.norm_eq_abs] using h₀ x) v u
  · rw [ite_eq_right h]
    have hpos : 0 < |axialLabelMomentum (r-m)|^4 := by
      apply pow_pos
      apply abs_pos.mpr
      exact mul_ne_zero (by positivity : 2*Real.pi ≠ 0) (by exact_mod_cast h)
    have hderiv := norm_inner_smoothL2Mul_le ((scalarMomentum 0)^[4] f)
      (smooth_iterate_scalarMomentum_zero hs 4) h₄ v u
    have heq := congrArg norm (inner_smoothL2Mul_iterated_axialMomentum f hs 4 r m hv hu)
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs] at heq
    rw [show C₄ / |axialLabelMomentum (r-m)|^4*‖v‖*‖u‖ =
        (C₄*‖v‖*‖u‖) / |axialLabelMomentum (r-m)|^4 by ring]
    apply (le_div_iff₀ hpos).mpr
    rw [mul_comm,← heq]
    exact hderiv

/-- Every moment through order two of the derivative-only envelope is
summable. The bound uses only the two axial supremum constants. -/
theorem summable_axialDerivativeEnvelope_moment {C₀ C₄ : ℝ} (h₀ : 0 ≤ C₀) (h₄ : 0 ≤ C₄)
    {p : ℕ} (hp : p ≤ 2) : Summable (fun j : ℤ => |(j : ℝ)|^p * axialDerivativeEnvelope C₀ C₄ j) := by
  have hS : Summable (fun j : ℤ => 1/(j : ℝ)^2) := Real.summable_one_div_int_pow.mpr (by decide)
  apply (hS.mul_left (C₄/(2*Real.pi)^4)).of_norm_bounded_eventually
  filter_upwards [eventually_cofinite_ne (0 : ℤ)] with j hj
  have hj₀ : 0 < |(j : ℝ)| := abs_pos.mpr (by exact_mod_cast hj)
  have hj₁ : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
  have hπ : 0 < 2*Real.pi := by positivity
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (axialDerivativeEnvelope_nonneg h₀ h₄ j)),
    axialDerivativeEnvelope,ite_eq_right hj,axialLabelMomentum,abs_mul,abs_of_pos hπ,mul_pow]
  have hrewrite : |(j : ℝ)|^p * (C₄/((2*Real.pi)^4*|(j : ℝ)|^4)) =
      (C₄/(2*Real.pi)^4) * (|(j : ℝ)|^p / |(j : ℝ)|^4) := by ring
  rw [hrewrite]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← sq_abs (j : ℝ)]
  apply (div_le_div_iff₀ (pow_pos hj₀ 4) (pow_pos hj₀ 2)).mpr
  have hpower := pow_le_pow_right₀ hj₁ hp
  simpa only [← pow_add, show (2+2 : ℕ) = 4 by decide,one_mul] using
    mul_le_mul_of_nonneg_right hpower (sq_nonneg |(j : ℝ)|)

end PeriodicAcoustic.Class37
