import PeriodicAcoustic.R053DirectionalFourier
import Mathlib.Analysis.Normed.Group.Tannery

/-! Strong directional differentiation of torus translations on the Fourier graph. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators ENNReal Topology

namespace PeriodicAcoustic.Remark053

open private fourier_coeffLinear expFrequency_hasDerivAt from PeriodicAcoustic.R053DirectionalFourier
open private exp_momentum_increment_le from PeriodicAcoustic.Class42WoundTranslation

attribute [local instance] circleHaarMeasureSpace

private theorem coeff_sub {d : Type*} [Fintype d] (f g : TorusL2 d) (n : d → ℤ) :
    mFourierCoeff (f-g : TorusL2 d) n = mFourierCoeff f n-mFourierCoeff g n := by
  rw [← mFourierBasis_repr,← mFourierBasis_repr,← mFourierBasis_repr,map_sub]
  rfl

theorem translate_flow_coeff {d : Type*} [Fintype d] (ω : d → ℝ) (s : ℝ)
    (f : TorusL2 d) (n : d → ℤ) :
    mFourierCoeff (translate (flowPoint ω s) f) n =
      Complex.exp ((directionFrequency ω n : ℂ)*Complex.I*s) * mFourierCoeff f n := by
  have hs : -flowPoint ω s = flowPoint ω (-s) := by
    funext j
    simp [flowPoint]
  have hn : directionFrequency ω (-n) = -directionFrequency ω n := by
    simp [directionFrequency,Finset.sum_neg_distrib]
  rw [translate_coeff,hs,mFourier_flowPoint,hn]
  simp only [Complex.ofReal_neg,neg_mul,mul_neg,neg_neg]

private theorem hasSum_torusParseval {d : Type*} [Fintype d] (v : TorusL2 d) :
    HasSum (fun n : d → ℤ => ‖mFourierCoeff v n‖^2) (‖v‖^2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, mFourierBasis.repr.norm_map,
    mFourierBasis_repr] using lp.hasSum_norm
      (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (mFourierBasis.repr v)

/-- The L² translation group is strongly differentiable at zero on its
maximal directional Fourier graph. -/
theorem hasDerivAt_translate_flow_zero {d : Type*} [Fintype d] (ω : d → ℝ)
    (f g : TorusL2 d) (hg : ∀ n : d → ℤ, mFourierCoeff g n =
      ((directionFrequency ω n : ℂ)*Complex.I)*mFourierCoeff f n) :
    HasDerivAt (fun s : ℝ => translate (flowPoint ω s) f) g 0 := by
  let Q (t : ℝ) := ((t⁻¹ : ℝ) : ℂ) • (translate (flowPoint ω t) f - f)
  have hQ (t : ℝ) (n : d → ℤ) : mFourierCoeff (Q t) n =
      ((t⁻¹ : ℝ) : ℂ) * ((Complex.exp ((directionFrequency ω n : ℂ)*Complex.I*t)-1) *
        mFourierCoeff f n) := by
    simp only [Q, fourier_coeffLinear, coeff_sub, translate_flow_coeff, sub_mul, one_mul]
  have hp (n : d → ℤ) : Tendsto (fun t => mFourierCoeff (Q t) n)
      (𝓝[≠] (0 : ℝ)) (𝓝 (mFourierCoeff g n)) := by
    have h := ((expFrequency_hasDerivAt (directionFrequency ω n) 0).mul_const
      (mFourierCoeff f n)).tendsto_slope_zero
    rw [hg]
    simpa only [hQ,zero_add,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one,one_mul,
      Complex.real_smul,sub_mul] using h
  have hb (t : ℝ) (n : d → ℤ) : ‖mFourierCoeff (Q t) n‖ ≤ ‖mFourierCoeff g n‖ := by
    by_cases ht : t = 0
    · simp [hQ,ht]
    have ht' : |t| ≠ 0 := abs_ne_zero.mpr ht
    rw [hQ,hg,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_inv]
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]
    calc
      _ ≤ |t|⁻¹ * ((|directionFrequency ω n| * |t|)*‖mFourierCoeff f n‖) := by
        apply mul_le_mul_of_nonneg_left
        · exact mul_le_mul_of_nonneg_right (exp_momentum_increment_le _ _) (norm_nonneg _)
        · exact inv_nonneg.mpr (abs_nonneg _)
      _ = _ := by field_simp [ht']
  have hD : Summable (fun n : d → ℤ => 4*‖mFourierCoeff g n‖^2) :=
    (hasSum_torusParseval g).summable.mul_left _
  have hP (n : d → ℤ) : Tendsto (fun t => ‖mFourierCoeff (Q t-g : TorusL2 d) n‖^2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa only [coeff_sub,sub_self,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      ((hp n).sub (tendsto_const_nhds (x := mFourierCoeff g n))).norm.pow 2
  have hB : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ n : d → ℤ,
      ‖‖mFourierCoeff (Q t-g : TorusL2 d) n‖^2‖ ≤ 4*‖mFourierCoeff g n‖^2 := by
    apply Eventually.of_forall
    intro t n
    rw [Real.norm_of_nonneg (sq_nonneg _), coeff_sub,
      ← show (2 * ‖mFourierCoeff g n‖)^2 = 4*‖mFourierCoeff g n‖^2 by ring]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
    exact (norm_sub_le _ _).trans (by linarith only [hb t n])
  have hN : Tendsto (fun t => ‖Q t-g‖^2) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa only [(hasSum_torusParseval _).tsum_eq,tsum_zero] using
      tendsto_tsum_of_dominated_convergence hD hP hB
  have hN' : Tendsto (fun t => ‖Q t-g‖) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hS := Real.continuous_sqrt.continuousAt.tendsto.comp hN
    simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hS
  have hz := tendsto_zero_iff_norm_tendsto_zero.mpr hN'
  have hQlim : Tendsto Q (𝓝[≠] (0 : ℝ)) (𝓝 g) := by
    simpa only [sub_add_cancel,zero_add] using hz.add (tendsto_const_nhds (x := g))
  have hZero : translate (flowPoint ω 0) f = f := by
    have he : flowPoint ω 0 = 0 := by funext j; simp [flowPoint]
    rw [he]
    apply Lp.ext
    filter_upwards [translate_ae 0 f] with x hx
    simpa only [add_zero] using hx
  exact hasDerivAt_iff_tendsto_slope_zero.mpr
    (by simpa only [Q,zero_add,hZero,RCLike.real_smul_eq_coe_smul (K := ℂ),RCLike.ofReal_eq_complex_ofReal] using hQlim)


end PeriodicAcoustic.Remark053
