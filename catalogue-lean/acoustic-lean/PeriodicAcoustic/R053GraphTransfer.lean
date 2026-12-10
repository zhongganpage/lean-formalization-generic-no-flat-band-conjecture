import PeriodicAcoustic.R053FlowLift
import PeriodicAcoustic.R053LineTransfer

/-! The physical Cauchy realization of directional Fourier graph systems. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ENNReal Interval

namespace PeriodicAcoustic.Remark053

attribute [local instance] circleHaarMeasureSpace

private theorem ac_comp_contraction {F : ℝ → ℂ} {a b : ℝ}
    (hF : AbsolutelyContinuousOnInterval F a b) (f : ℂ → ℝ)
    (hf : ∀ x y, dist (f x) (f y) ≤ dist x y) :
    AbsolutelyContinuousOnInterval (fun t => f (F t)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hF ⊢
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := hF ε hε
  refine ⟨δ,hδ,fun E hE hlen => ?_⟩
  exact (Finset.sum_le_sum (fun i _ => hf _ _)).trans_lt (h E hE hlen)

private theorem ac_re {F : ℝ → ℂ} {a b : ℝ}
    (hF : AbsolutelyContinuousOnInterval F a b) :
    AbsolutelyContinuousOnInterval (fun t => (F t).re) a b :=
  ac_comp_contraction hF Complex.re (fun x y => by
    simpa only [Real.dist_eq,Complex.sub_re,dist_eq_norm,Real.norm_eq_abs] using Complex.abs_re_le_norm (x-y))

private theorem ac_im {F : ℝ → ℂ} {a b : ℝ}
    (hF : AbsolutelyContinuousOnInterval F a b) :
    AbsolutelyContinuousOnInterval (fun t => (F t).im) a b :=
  ac_comp_contraction hF Complex.im (fun x y => by
    simpa only [Real.dist_eq,Complex.sub_im,dist_eq_norm,Real.norm_eq_abs] using Complex.abs_im_le_norm (x-y))

private theorem directionalGauge_eq (p τ : ℝ) :
    directionalGauge p τ = fun t : ℝ => Complex.exp (((p : ℂ)*Complex.I-(τ : ℂ))*(t : ℂ)) := by
  funext t
  unfold directionalGauge
  congr 1
  rw [add_mul,mul_assoc (τ : ℂ),Complex.I_mul_I,mul_neg,mul_one,sub_eq_add_neg]

private theorem directionalGauge_hasDerivAt (p τ t : ℝ) :
    HasDerivAt (directionalGauge p τ) (((p : ℂ)*Complex.I-(τ : ℂ))*directionalGauge p τ t) t := by
  let q := (p : ℂ)*Complex.I-(τ : ℂ)
  have hcast : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := by
    simpa only [id_eq,Complex.ofReal_one] using (hasDerivAt_id t).ofReal_comp
  rw [directionalGauge_eq]
  simpa only [mul_one,mul_comm _ q,q] using (hcast.const_mul q).cexp

private theorem directionalGauge_ac (p τ a b : ℝ) :
    AbsolutelyContinuousOnInterval (directionalGauge p τ) a b := by
  rw [directionalGauge_eq]
  have hcast : ContDiff ℝ 1 (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
  have h : ContDiff ℝ 1 (fun t : ℝ => ((p : ℂ)*Complex.I-(τ : ℂ))*(t : ℂ)) :=
    contDiff_const.mul hcast
  exact h.cexp.contDiffOn.absolutelyContinuousOnInterval

/-- The two periodic first-order Fourier graph equations give the actual
almost-everywhere AC Cauchy trajectories for the gauged scalar equation. -/
theorem hasAELineCauchyData_of_directional_graph {d : Type*} [Fintype d]
    (ω : d → ℝ) (p τ : ℝ) (a b : UnitAddTorus d → ℝ) (u w du dw : TorusL2 d)
    (huGraph : ∀ n : d → ℤ, mFourierCoeff du n =
      ((directionFrequency ω n : ℂ)*Complex.I)*mFourierCoeff u n)
    (hwGraph : ∀ n : d → ℤ, mFourierCoeff dw n =
      ((directionFrequency ω n : ℂ)*Complex.I)*mFourierCoeff w n)
    (hu : ∀ᵐ x ∂(volume : Measure (UnitAddTorus d)),
      du x = (a x : ℂ)*w x - ((p : ℂ)*Complex.I-(τ : ℂ))*u x)
    (hw : ∀ᵐ x ∂(volume : Measure (UnitAddTorus d)),
      dw x = (b x : ℂ)*u x - ((p : ℂ)*Complex.I-(τ : ℂ))*w x)
    (C : ℝ) (hC : ∀ᵐ x ∂(volume : Measure (UnitAddTorus d)), |a x+b x| ≤ C) :
    HasAELineCauchyData ω p τ u w := by
  intro s
  filter_upwards [ae_exists_flow_curve ω u du huGraph s,ae_exists_flow_curve ω w dw hwGraph s,
    ae_along_flow_of_ae ω hu,ae_along_flow_of_ae ω hw,ae_along_flow_of_ae ω hC] with x hx hx' hUeq hWeq hbnd
  obtain ⟨U,hUac,hU0,hUs,hUae,hUd⟩ := hx
  obtain ⟨W,hWac,hW0,hWs,hWae,hWd⟩ := hx'
  let A (t : ℝ) := a (x+flowPoint ω t)
  let B (t : ℝ) := b (x+flowPoint ω t)
  let G := directionalGauge p τ
  let U' (t : ℝ) := G t*U t
  let W' (t : ℝ) := G t*W t
  have hUA (l r : ℝ) : AbsolutelyContinuousOnInterval U' l r :=
    (directionalGauge_ac p τ l r).fun_smul (hUac l r)
  have hWA (l r : ℝ) : AbsolutelyContinuousOnInterval W' l r :=
    (directionalGauge_ac p τ l r).fun_smul (hWac l r)
  have hEq : ∀ᵐ t : ℝ, HasDerivAt U' ((A t : ℂ)*W' t) t ∧ HasDerivAt W' ((B t : ℂ)*U' t) t := by
    filter_upwards [hUd,hWd,hUae,hWae,hUeq,hWeq] with t hUt hWt hUe hWe hdu hdw
    have hGu := (directionalGauge_hasDerivAt p τ t).mul hUt
    have hGw := (directionalGauge_hasDerivAt p τ t).mul hWt
    rw [hdu, ← hUe, ← hWe] at hGu
    rw [hdw, ← hUe, ← hWe] at hGw
    have heU : (((p : ℂ)*Complex.I-(τ : ℂ))* G t)*U t +
        G t*((A t : ℂ)*W t-((p : ℂ)*Complex.I-(τ : ℂ))*U t) = (A t : ℂ)*W' t := by
      dsimp only [W']
      ring
    have heW : (((p : ℂ)*Complex.I-(τ : ℂ))* G t)*W t +
        G t*((B t : ℂ)*U t-((p : ℂ)*Complex.I-(τ : ℂ))*W t) = (B t : ℂ)*U' t := by
      dsimp only [U']
      ring
    exact ⟨heU ▸ hGu,heW ▸ hGw⟩
  have hPair : ComplexCauchyPair A B U' W' := by
    constructor
    · refine ⟨fun l r => ac_re (hUA l r),fun l r => ac_re (hWA l r),?_⟩
      filter_upwards [hEq] with t ht
      exact ⟨by
        simpa only [Function.comp_def,Complex.reCLM_apply,Complex.mul_re,Complex.ofReal_re,
          Complex.ofReal_im,zero_mul,sub_zero] using
          Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ht.1,
        by
        simpa only [Function.comp_def,Complex.reCLM_apply,Complex.mul_re,Complex.ofReal_re,
          Complex.ofReal_im,zero_mul,sub_zero] using
          Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ht.2⟩
    · refine ⟨fun l r => ac_im (hUA l r),fun l r => ac_im (hWA l r),?_⟩
      filter_upwards [hEq] with t ht
      exact ⟨by
        simpa only [Function.comp_def,Complex.imCLM_apply,Complex.mul_im,Complex.ofReal_re,
          Complex.ofReal_im,zero_mul,add_zero] using
          Complex.imCLM.hasFDerivAt.comp_hasDerivAt t ht.1,
        by
        simpa only [Function.comp_def,Complex.imCLM_apply,Complex.mul_im,Complex.ofReal_re,
          Complex.ofReal_im,zero_mul,add_zero] using
          Complex.imCLM.hasFDerivAt.comp_hasDerivAt t ht.2⟩
  refine ⟨A,B,U',W',C,hPair,hbnd,?_,?_,?_,?_⟩
  · simp [U',G,directionalGauge,hU0]
  · simp [W',G,directionalGauge,hW0]
  · simp [U',G,hUs]
  · simp [W',G,hWs]


end PeriodicAcoustic.Remark053
