import PeriodicAcoustic.R053DirectionalFourier
import PeriodicAcoustic.R053CauchyPhase
import Mathlib.Analysis.Complex.Basic

/-! Zero current and the exact lattice resonance forced by real scalar flow data. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Remark053

attribute [local instance] circleHaarMeasureSpace
local instance : (volume : Measure UnitAddCircle).IsAddHaarMeasure :=
  inferInstanceAs AddCircle.haarAddCircle.IsAddHaarMeasure

def directionalGauge (p τ s : ℝ) : ℂ :=
  Complex.exp (((p : ℂ) + (τ : ℂ)*Complex.I)*Complex.I*s)

private theorem directionalGauge_exp (p τ s : ℝ) :
    directionalGauge p τ s = Complex.exp (((-τ*s : ℝ) : ℂ) + (p : ℂ)*Complex.I*s) := by
  unfold directionalGauge
  congr 1
  push_cast
  linear_combination (τ : ℂ)*(s : ℂ)*Complex.I_mul_I

theorem directionalGauge_norm_sq (p τ s : ℝ) :
    ‖directionalGauge p τ s‖^2 = Real.exp (-2*τ*s) := by
  rw [directionalGauge_exp,Complex.norm_exp,pow_two,← Real.exp_add]
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,
    Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]
  congr 1
  ring

theorem directionalGauge_phase (p τ s : ℝ) :
    directionalGauge p τ s ^ 2 / ((‖directionalGauge p τ s‖^2 : ℝ) : ℂ) =
      Complex.exp ((2*p : ℝ)*Complex.I*s) := by
  rw [directionalGauge_norm_sq,directionalGauge_exp,pow_two,← Complex.exp_add,
    Complex.ofReal_exp,← Complex.exp_sub]
  congr 1
  push_cast
  ring

/-- Absolutely continuous orbit data for the gauged physical value and
flux, at both endpoints of every translated flow segment. -/
def HasAELineCauchyData {d : Type*} [Fintype d] (ω : d → ℝ) (p τ : ℝ)
    (u w : TorusL2 d) : Prop :=
  ∀ s : ℝ, ∀ᵐ x ∂(volume : Measure (UnitAddTorus d)),
    ∃ a b : ℝ → ℝ, ∃ U W : ℝ → ℂ, ∃ C : ℝ,
      ComplexCauchyPair a b U W ∧ (∀ᵐ t : ℝ, |a t+b t| ≤ C) ∧
      U 0 = u x ∧ W 0 = w x ∧
      U s = directionalGauge p τ s * u (x+flowPoint ω s) ∧
      W s = directionalGauge p τ s * w (x+flowPoint ω s)

theorem ae_cauchyCurrent_eq_zero_of_line_data {d : Type*} [Fintype d]
    (ω : d → ℝ) (p τ : ℝ) (hτ : τ ≠ 0) (u w : TorusL2 d)
    (h : HasAELineCauchyData ω p τ u w) :
    ∀ᵐ x ∂(volume : Measure (UnitAddTorus d)), cauchyCurrent (u x) (w x) = 0 := by
  let J (x : UnitAddTorus d) := cauchyCurrent (u x) (w x)
  have hJ : Integrable J volume := by
    have hI := Complex.imCLM.integrable_comp (L2.integrable_inner (𝕜 := ℂ) u w)
    simpa only [J,cauchyCurrent,Complex.imCLM_apply,RCLike.inner_apply',Complex.mul_im,
      Complex.conj_re,Complex.conj_im,neg_mul,sub_eq_add_neg,mul_comm] using hI
  let c := Real.exp (-2*τ)
  have hc : c ≠ 1 := by
    intro he
    have hz : -2*τ = 0 := Real.exp_injective (he.trans Real.exp_zero.symm)
    exact hτ (by linarith only [hz])
  have hScale : ∀ᵐ x ∂(volume : Measure (UnitAddTorus d)), c * J (x+flowPoint ω 1) = J x := by
    filter_upwards [h 1] with x hx
    obtain ⟨a,b,U,W,C,hPair,_,hu,hw,hu',hw'⟩ := hx
    have h' := hPair.current_constant 0 1
    rw [hu,hw,hu',hw',cauchyCurrent_mul,directionalGauge_norm_sq,mul_one] at h'
    exact h'
  have hInt : c * (∫ x, ‖J x‖) = ∫ x, ‖J x‖ := by
    have hs := integral_add_right_eq_self (μ := (volume : Measure (UnitAddTorus d))) (fun x : UnitAddTorus d => ‖J x‖) (flowPoint ω 1)
    calc
      _ = c * (∫ x, ‖J (x+flowPoint ω 1)‖) := congrArg (fun r => c*r) hs.symm
      _ = _ := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [hScale] with x hx
        have hn := congrArg (fun z : ℝ => ‖z‖) hx
        rwa [norm_mul,Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le] at hn
  have h0 : (∫ x, ‖J x‖) = 0 := by
    by_contra hn
    exact hc (mul_right_cancel₀ hn (hInt.trans (one_mul _).symm))
  have hz := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x => norm_nonneg (J x))
    hJ.norm).mp h0
  filter_upwards [hz] with x hx
  exact norm_eq_zero.mp hx

/-- Transport of the projective phase forces an actual lattice resonance.
In particular nonresonance excludes every nonzero L² value admitting
the real linewise Cauchy realization. -/
theorem resonance_of_ae_line_cauchy_data {d : Type*} [Fintype d]
    (ω : d → ℝ) (p τ : ℝ) (hτ : τ ≠ 0) (u w : TorusL2 d) (hu : u ≠ 0)
    (h : HasAELineCauchyData ω p τ u w) :
    ∃ n : d → ℤ, directionFrequency ω n = 2*p := by
  have hJ := ae_cauchyCurrent_eq_zero_of_line_data ω p τ hτ u w h
  let fp (x : UnitAddTorus d) := cauchyPhase (u x) (w x)
  have hfp : MemLp fp 2 (volume : Measure (UnitAddTorus d)) := by
    have huM := (Lp.memLp u).aestronglyMeasurable
    have hwM := (Lp.memLp w).aestronglyMeasurable
    have hN := Complex.continuous_ofReal.comp_aestronglyMeasurable ((huM.norm.pow 2).add (hwM.norm.pow 2))
    have hm : AEStronglyMeasurable fp volume :=
      ((((huM.pow 2).add (hwM.pow 2)).aemeasurable.div hN.aemeasurable)).aestronglyMeasurable
    apply MemLp.of_bound hm 1
    exact Eventually.of_forall fun x => norm_cauchyPhase_le (u x) (w x)
  let f : TorusL2 d := hfp.toLp fp
  have hfAE : f =ᵐ[volume] fp := hfp.coeFn_toLp
  have hf : f ≠ 0 := by
    intro hz
    have he : f =ᵐ[volume] (0 : UnitAddTorus d → ℂ) := Lp.eq_zero_iff_ae_eq_zero.mp hz
    apply hu
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    filter_upwards [hJ,hfAE,he] with x hj hx hx'
    by_contra hxu
    have hn := norm_cauchyPhase_of_nonzero_zeroCurrent (u x) (w x) (Or.inl hxu) hj
    change ‖fp x‖ = 1 at hn
    rw [← hx,hx',Pi.zero_apply,norm_zero] at hn
    norm_num at hn
  have he (s : ℝ) : ∀ᵐ x ∂(volume : Measure (UnitAddTorus d)), fp (x+flowPoint ω s) =
      Complex.exp (((-(2*p) : ℝ) : ℂ)*Complex.I*s) * fp x := by
    filter_upwards [h s,hJ] with x hx hj
    obtain ⟨a,b,U,W,C,hPair,hC,hu,hw,hu',hw'⟩ := hx
    have hj' : cauchyCurrent (U 0) (W 0) = 0 := by rwa [hu,hw]
    have hphase := hPair.phase_constant hC 0 s hj'
    rw [hu,hw,hu',hw',cauchyPhase_mul,directionalGauge_phase] at hphase
    have hm : Complex.exp (((-(2*p) : ℝ) : ℂ)*Complex.I*s) *
        Complex.exp ((2*p : ℝ)*Complex.I*s) = 1 := by
      rw [← Complex.exp_add,← Complex.exp_zero]
      congr 1
      push_cast
      ring
    change Complex.exp ((2*p : ℝ)*Complex.I*s) * fp (x+flowPoint ω s) = fp x at hphase
    rw [← hphase,← mul_assoc,hm,one_mul]
  have hT (s : ℝ) : translate (flowPoint ω s) f =
      Complex.exp (((-(2*p) : ℝ) : ℂ)*Complex.I*s) • f := by
    apply Lp.ext
    filter_upwards [translate_ae (flowPoint ω s) f, Lp.coeFn_smul
      (Complex.exp (((-(2*p) : ℝ) : ℂ)*Complex.I*s)) f, hfAE,
      (measurePreserving_add_right volume (flowPoint ω s)).quasiMeasurePreserving.ae hfAE,
      he s] with x ht hsc hs ht' hp
    rw [ht,hsc,Pi.smul_apply,smul_eq_mul,hs,ht',hp]
  obtain ⟨n,hn⟩ := resonance_of_flow_character ω (-(2*p)) f hf hT
  refine ⟨-n,?_⟩
  rw [show directionFrequency ω (-n) = -directionFrequency ω n by
    simp [directionFrequency,Finset.sum_neg_distrib],hn,neg_neg]


end PeriodicAcoustic.Remark053
