import PeriodicAcoustic.R053DirectionalProduct

/-! Reciprocal rule on the weak directional graph. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped Topology

namespace PeriodicAcoustic.Remark053

attribute [local instance] circleHaarMeasureSpace
local instance : (volume : Measure UnitAddCircle).IsAddHaarMeasure :=
  inferInstanceAs AddCircle.haarAddCircle.IsAddHaarMeasure

open private expFrequency_hasDerivAt from PeriodicAcoustic.R053DirectionalFourier

variable {d : Type*} [Fintype d]

namespace BoundedTorusMultiplier

def reciprocal (B : BoundedTorusMultiplier d) (c : ℝ) (hc : 0 < c)
    (hb : ∀ᵐ x ∂torusMeasure d, c ≤ ‖B.value x‖) : BoundedTorusMultiplier d where
  value x := (B.value x)⁻¹
  aestronglyMeasurable := B.aestronglyMeasurable.aemeasurable.inv.aestronglyMeasurable
  bound := c⁻¹
  norm_le := by
    filter_upwards [hb] with x hx
    rw [norm_inv]
    exact inv_anti₀ hc hx

def shifted (B : BoundedTorusMultiplier d) (y : UnitAddTorus d) : BoundedTorusMultiplier d where
  value x := B.value (x+y)
  aestronglyMeasurable := B.aestronglyMeasurable.comp_quasiMeasurePreserving
    (measurePreserving_add_right (torusMeasure d) y).quasiMeasurePreserving
  bound := B.bound
  norm_le := (measurePreserving_add_right (torusMeasure d) y).quasiMeasurePreserving.ae B.norm_le

def times (B C : BoundedTorusMultiplier d) : BoundedTorusMultiplier d where
  value x := B.value x * C.value x
  aestronglyMeasurable := B.aestronglyMeasurable.mul C.aestronglyMeasurable
  bound := max 0 B.bound * max 0 C.bound
  norm_le := by
    filter_upwards [B.norm_le,C.norm_le] with x hB hC
    rw [norm_mul]
    exact mul_le_mul (hB.trans (le_max_right _ _)) (hC.trans (le_max_right _ _))
      (norm_nonneg _) (le_max_left _ _)

def negative (B : BoundedTorusMultiplier d) : BoundedTorusMultiplier d where
  value x := - B.value x
  aestronglyMeasurable := B.aestronglyMeasurable.neg
  bound := B.bound
  norm_le := by simpa using B.norm_le

theorem norm_prodL2_le (B : BoundedTorusMultiplier d) (u : TorusL2 d) :
    ‖B.prodL2 u‖ ≤ B.bound * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [B.prodL2_ae u,B.norm_le] with x hx hb
  rw [hx,norm_mul]
  exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

end BoundedTorusMultiplier

def directionalQuotient (ω : d → ℝ) (u : TorusL2 d) (t : ℝ) : TorusL2 d :=
  ((t⁻¹ : ℝ) : ℂ) • (translate (flowPoint ω t) u - u)

private theorem translate_flow_zero (ω : d → ℝ) (u : TorusL2 d) :
    translate (flowPoint ω 0) u = u := by
  have he : flowPoint ω 0 = 0 := by funext j; simp [flowPoint]
  rw [he]
  apply Lp.ext
  filter_upwards [translate_ae 0 u] with x hx
  simpa only [add_zero] using hx

theorem directionalQuotient_tendsto (ω : d → ℝ) {u du : TorusL2 d}
    (h : InDirectionalGraph ω u du) :
    Tendsto (directionalQuotient ω u) (𝓝[≠] (0 : ℝ)) (𝓝 du) := by
  have h' := (hasDerivAt_translate_flow_zero ω u du h).tendsto_slope_zero
  change Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) • (translate (flowPoint ω t) u-u))
    (𝓝[≠] (0 : ℝ)) (𝓝 du)
  simpa only [zero_add,translate_flow_zero,
    RCLike.real_smul_eq_coe_smul (K := ℂ),RCLike.ofReal_eq_complex_ofReal] using h'

theorem directionalGraph_of_quotient_tendsto (ω : d → ℝ) {u du : TorusL2 d}
    (h : Tendsto (directionalQuotient ω u) (𝓝[≠] (0 : ℝ)) (𝓝 du)) :
    InDirectionalGraph ω u du := by
  intro n
  have hQ (t : ℝ) : mFourierCoeff (directionalQuotient ω u t) n =
      ((t⁻¹ : ℝ) : ℂ) * ((Complex.exp ((directionFrequency ω n : ℂ)*Complex.I*t)-1) *
        mFourierCoeff u n) := by
    simp only [directionalQuotient,torusFourier_smul,torusFourier_sub,
      translate_flow_coeff,sub_mul,one_mul]
  have h₁ := ((torusFourierCLM n).continuous.continuousAt (x := du)).tendsto.comp h
  simp only [Function.comp_def,torusFourierCLM_apply] at h₁
  have h' := ((expFrequency_hasDerivAt (directionFrequency ω n) 0).mul_const
    (mFourierCoeff u n)).tendsto_slope_zero
  have h₂ : Tendsto (fun t => mFourierCoeff (directionalQuotient ω u t) n)
      (𝓝[≠] (0 : ℝ)) (𝓝 (((directionFrequency ω n : ℂ)*Complex.I)*mFourierCoeff u n)) := by
    simpa only [hQ,zero_add,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one,one_mul,
      Complex.real_smul,sub_mul] using h'
  exact tendsto_nhds_unique h₁ h₂

theorem translate_multiplier_ae (B : BoundedTorusMultiplier d) (y : UnitAddTorus d) :
    ∀ᵐ x ∂torusMeasure d, translate y B.l2 x = B.value (x+y) := by
  filter_upwards [translate_ae y B.l2,
    (measurePreserving_add_right (torusMeasure d) y).quasiMeasurePreserving.ae B.l2_ae]
    with x hx hy
  exact hx.trans hy

private theorem quotient_multiplier_ae (ω : d → ℝ) (B : BoundedTorusMultiplier d) (t : ℝ) :
    ∀ᵐ x ∂torusMeasure d, directionalQuotient ω B.l2 t x =
      ((t⁻¹ : ℝ) : ℂ) * (B.value (x+flowPoint ω t)-B.value x) := by
  filter_upwards [Lp.coeFn_smul (((t⁻¹ : ℝ) : ℂ)) (translate (flowPoint ω t) B.l2 - B.l2),
    Lp.coeFn_sub (translate (flowPoint ω t) B.l2) B.l2,
    translate_multiplier_ae B (flowPoint ω t),B.l2_ae] with x hx hsub hT hB
  change (((t⁻¹ : ℝ) : ℂ) • (translate (flowPoint ω t) B.l2 - B.l2) : TorusL2 d) x = _
  rw [hx,Pi.smul_apply,smul_eq_mul,hsub,Pi.sub_apply,hT,hB]

/-- The graph derivative of the reciprocal under an essential positive lower bound. -/
theorem directionalGraph_reciprocal (ω : d → ℝ) (B DB : BoundedTorusMultiplier d)
    (h : InDirectionalGraph ω B.l2 DB.l2) (c : ℝ) (hc : 0 < c)
    (hb : ∀ᵐ x ∂torusMeasure d, c ≤ ‖B.value x‖) :
    let R := B.reciprocal c hc hb
    InDirectionalGraph ω R.l2 ((((R.times R).times DB).negative).l2) := by
  let R := B.reciprocal c hc hb
  let DR := ((R.times R).times DB).negative
  change InDirectionalGraph ω R.l2 DR.l2
  apply directionalGraph_of_quotient_tendsto
  let g (t : ℝ) := directionalQuotient ω B.l2 t - DB.l2
  let v (t : ℝ) := translate (flowPoint ω t) B.l2 - B.l2
  let A (t : ℝ) := (R.shifted (flowPoint ω t)).times R
  let C (t : ℝ) := (A t).times (R.times DB)
  have hEq (t : ℝ) : directionalQuotient ω R.l2 t - DR.l2 =
      -((A t).prodL2 (g t)) + (C t).prodL2 (v t) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (directionalQuotient ω R.l2 t) DR.l2,
      Lp.coeFn_add (-((A t).prodL2 (g t))) ((C t).prodL2 (v t)),
      Lp.coeFn_neg ((A t).prodL2 (g t)), (A t).prodL2_ae (g t), (C t).prodL2_ae (v t),
      Lp.coeFn_sub (directionalQuotient ω B.l2 t) DB.l2, DB.l2_ae, DR.l2_ae,
      quotient_multiplier_ae ω B t, quotient_multiplier_ae ω R t,
      Lp.coeFn_sub (translate (flowPoint ω t) B.l2) B.l2, B.l2_ae,
      translate_multiplier_ae B (flowPoint ω t), hb,
      (measurePreserving_add_right (torusMeasure d) (flowPoint ω t)).quasiMeasurePreserving.ae hb]
      with x hleft hright hneg hA hC hg hDB hDR hQB hQR hv hB hTB hBx hBy
    change ((directionalQuotient ω R.l2 t - DR.l2 : TorusL2 d) x) =
      ((-((A t).prodL2 (g t)) + (C t).prodL2 (v t) : TorusL2 d) x)
    change (g t) x = _ at hg
    change (v t) x = _ at hv
    rw [hleft,hright,Pi.sub_apply,Pi.add_apply,hneg,Pi.neg_apply,hA,hC,hg,hv,
      Pi.sub_apply,Pi.sub_apply,hQB,hQR,hDB,hDR,hB,hTB]
    have hx : B.value x ≠ 0 := norm_pos_iff.mp (hc.trans_le hBx)
    have hy : B.value (x+flowPoint ω t) ≠ 0 := norm_pos_iff.mp (hc.trans_le hBy)
    simp only [C,A,DR,R,BoundedTorusMultiplier.negative,BoundedTorusMultiplier.times,
      BoundedTorusMultiplier.shifted,BoundedTorusMultiplier.reciprocal]
    field_simp [hx,hy]
    ring
  have hnorm (t : ℝ) :
      ‖directionalQuotient ω R.l2 t-DR.l2‖ ≤
        (c⁻¹*c⁻¹)*‖g t‖ + ((c⁻¹*c⁻¹)*(c⁻¹*max 0 DB.bound))*‖v t‖ := by
    rw [hEq]
    have h₁ := (A t).norm_prodL2_le (g t)
    have h₂ := (C t).norm_prodL2_le (v t)
    have hn : 0 ≤ c⁻¹ := (inv_pos.mpr hc).le
    simp only [A,C,R,BoundedTorusMultiplier.times,BoundedTorusMultiplier.shifted,
      BoundedTorusMultiplier.reciprocal,max_eq_right hn,
      max_eq_right (mul_nonneg hn hn),max_eq_right (mul_nonneg hn (le_max_left _ _))] at h₁ h₂
    exact (norm_add_le _ _).trans (by rw [norm_neg]; exact add_le_add h₁ h₂)
  have hg : Tendsto g (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa only [g,sub_self] using
      (directionalQuotient_tendsto ω h).sub (tendsto_const_nhds (x := DB.l2))
  have hv : Tendsto v (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have ht := (hasDerivAt_translate_flow_zero ω B.l2 DB.l2 h).continuousAt
    rw [ContinuousAt,translate_flow_zero] at ht
    simpa only [v,sub_self] using
      (ht.mono_left nhdsWithin_le_nhds).sub (tendsto_const_nhds (x := B.l2))
  have h0 : Tendsto (fun t => directionalQuotient ω R.l2 t - DR.l2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) hnorm ?_
    simpa only [norm_zero,mul_zero,add_zero] using ((hg.norm.const_mul (c⁻¹*c⁻¹)).add
      (hv.norm.const_mul ((c⁻¹*c⁻¹)*(c⁻¹*max 0 DB.bound))))
  simpa only [sub_add_cancel,zero_add] using h0.add (tendsto_const_nhds (x := DR.l2))


end PeriodicAcoustic.Remark053
