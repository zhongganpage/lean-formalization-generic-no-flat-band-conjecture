import PeriodicAcoustic.R053DirectionalTranslationDerivative
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! Fundamental theorem for the directional graph along translated torus orbits. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ENNReal InnerProductSpace ComplexConjugate Interval

namespace PeriodicAcoustic.Remark053

attribute [local instance] circleHaarMeasureSpace
local instance : (volume : Measure UnitAddCircle).IsAddHaarMeasure :=
  inferInstanceAs AddCircle.haarAddCircle.IsAddHaarMeasure

theorem continuous_flowPoint {d : Type*} (ω : d → ℝ) : Continuous (flowPoint ω) := by
  apply continuous_pi
  intro j
  exact (AddCircle.continuous_mk' 1).comp (continuous_id.mul continuous_const)

theorem flowPoint_add {d : Type*} (ω : d → ℝ) (s t : ℝ) :
    flowPoint ω (s+t) = flowPoint ω s+flowPoint ω t := by
  funext j
  change (((s+t)*ω j : ℝ) : UnitAddCircle) = ↑(s*ω j : ℝ) + ↑(t*ω j : ℝ)
  rw [← AddCircle.coe_add, add_mul]

private theorem translate_add_apply {d : Type*} [Fintype d] (a b : UnitAddTorus d) (f : TorusL2 d) :
    translate a (translate b f) = translate (a+b) f := by
  apply Lp.ext
  filter_upwards [translate_ae a (translate b f), translate_ae (a+b) f,
    (measurePreserving_add_right volume a).quasiMeasurePreserving.ae (translate_ae b f)] with x ha hab hb
  rw [ha,hb,hab,add_assoc]

theorem hasDerivAt_translate_flow {d : Type*} [Fintype d] (ω : d → ℝ)
    (f g : TorusL2 d) (hg : ∀ n : d → ℤ, mFourierCoeff g n =
      ((directionFrequency ω n : ℂ)*Complex.I)*mFourierCoeff f n) (s : ℝ) :
    HasDerivAt (fun t : ℝ => translate (flowPoint ω t) f) (translate (flowPoint ω s) g) s := by
  let A := ((translate (flowPoint ω s)).toContinuousLinearMap).restrictScalars ℝ
  have h := A.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_translate_flow_zero ω f g hg)
  have hk : HasDerivAt (fun t : ℝ => t-s) 1 s := (hasDerivAt_id s).sub_const s
  have h' := h.scomp_of_eq s hk (sub_self s).symm
  have he : (fun t : ℝ => A (translate (flowPoint ω (t-s)) f)) =
      fun t : ℝ => translate (flowPoint ω t) f := by
    funext t
    change translate (flowPoint ω s) (translate (flowPoint ω (t-s)) f) = _
    rw [translate_add_apply, ← flowPoint_add, show s+(t-s) = t by ring]
  have hAg : A g = translate (flowPoint ω s) g := rfl
  simpa only [Function.comp_def,one_smul,he,hAg] using h'

theorem flow_shear_preserving {d : Type*} [Fintype d] (ω : d → ℝ) (ν : Measure ℝ)
    [SFinite ν] (μ : Measure (UnitAddTorus d)) [SFinite μ] [μ.IsAddRightInvariant] :
    MeasurePreserving (fun z : ℝ × UnitAddTorus d => (z.1,z.2+flowPoint ω z.1))
      (ν.prod μ) (ν.prod μ) :=
  (MeasurePreserving.id ν).skew_product (g := fun t x => x+flowPoint ω t)
    (measurable_snd.add ((continuous_flowPoint ω).measurable.comp measurable_fst))
    (Eventually.of_forall fun t => (measurePreserving_add_right μ (flowPoint ω t)).map_eq)

theorem integrable_flow_pullback {d : Type*} [Fintype d] (ω : d → ℝ)
    (G : UnitAddTorus d → ℂ) (hG : Integrable G volume) (a b : ℝ) :
    Integrable (fun z : ℝ × UnitAddTorus d => G (z.2+flowPoint ω z.1))
      ((volume.restrict (uIoc a b)).prod volume) := by
  let ν := volume.restrict (uIoc a b)
  let inst : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr
    (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_ne_top)
  exact (flow_shear_preserving ω ν volume).integrable_comp_of_integrable (hG.comp_snd ν)

private theorem setIndicator_memLp {d : Type*} [Fintype d] (S : Set (UnitAddTorus d))
    (hS : MeasurableSet S) : MemLp (S.indicator (fun _ => (1 : ℂ))) 2 volume := by
  apply MemLp.of_bound (stronglyMeasurable_const.aestronglyMeasurable.indicator hS) 1
  exact Eventually.of_forall fun x => by
    by_cases hx : x ∈ S <;> simp [Set.indicator,hx]

private def setIntegralCLM {d : Type*} [Fintype d] (S : Set (UnitAddTorus d))
    (hS : MeasurableSet S) : TorusL2 d →L[ℂ] ℂ :=
  innerSL ℂ ((setIndicator_memLp S hS).toLp _)

private theorem setIntegralCLM_apply {d : Type*} [Fintype d] (S : Set (UnitAddTorus d))
    (hS : MeasurableSet S) (v : TorusL2 d) :
    setIntegralCLM S hS v = ∫ x in S, v x := by
  let U := (setIndicator_memLp S hS).toLp _
  change inner ℂ U v = _
  rw [L2.inner_def, ← integral_indicator hS]
  apply integral_congr_ae
  filter_upwards [(setIndicator_memLp S hS).coeFn_toLp] with x hx
  change U x = S.indicator (fun _ => (1 : ℂ)) x at hx
  rw [hx,RCLike.inner_apply']
  by_cases hs : x ∈ S <;> simp [hs]

/-- An L² graph derivative gives the actual pointwise primitive identity at
each fixed pair of times, almost everywhere in the base point. -/
theorem ae_flow_sub_eq_integral {d : Type*} [Fintype d] (ω : d → ℝ)
    (f g : TorusL2 d) (hg : ∀ n : d → ℤ, mFourierCoeff g n =
      ((directionFrequency ω n : ℂ)*Complex.I)*mFourierCoeff f n)
    (G : UnitAddTorus d → ℂ) (hGae : g =ᵐ[volume] G) (s : ℝ) :
    ∀ᵐ x ∂(volume : Measure (UnitAddTorus d)),
      f (x+flowPoint ω s)-f x = ∫ t in (0:ℝ)..s, G (x+flowPoint ω t) := by
  have hGi : Integrable G volume := ((Lp.memLp g).integrable (by norm_num)).congr hGae
  have hFi : Integrable (fun x : UnitAddTorus d => f (x+flowPoint ω s)-f x) volume :=
    ((measurePreserving_add_right volume (flowPoint ω s)).integrable_comp_of_integrable
      ((Lp.memLp f).integrable (by norm_num))).sub ((Lp.memLp f).integrable (by norm_num))
  let H (x : UnitAddTorus d) := ∫ t in (0:ℝ)..s, G (x+flowPoint ω t)
  have hProd := integrable_flow_pullback ω G hGi 0 s
  have hHi : Integrable H volume := by
    have h := hProd.integral_prod_right
    by_cases hs : (0 : ℝ) ≤ s
    · simpa only [H,intervalIntegral.intervalIntegral_eq_integral_uIoc,ite_eq_left hs,one_smul] using h
    · have he : H = -(fun x : UnitAddTorus d => ∫ t in uIoc 0 s, G (x+flowPoint ω t)) := by
        funext x
        simp only [H,intervalIntegral.intervalIntegral_eq_integral_uIoc,ite_eq_right hs,neg_one_smul,
          Pi.neg_apply]
      rw [he]
      exact h.neg
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ H hFi hHi ?_
  intro S hS _
  let L := (setIntegralCLM S hS).restrictScalars ℝ
  let K (t : ℝ) := ∫ x in S, G (x+flowPoint ω t)
  have hProdS : Integrable (fun z : ℝ × UnitAddTorus d => G (z.2+flowPoint ω z.1))
      ((volume.restrict (uIoc 0 s)).prod (volume.restrict S)) :=
    hProd.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have hKi : IntervalIntegrable K volume 0 s := intervalIntegrable_iff.mpr hProdS.integral_prod_left
  have hEq (t : ℝ) : L (translate (flowPoint ω t) g) = K t := by
    change setIntegralCLM S hS (translate (flowPoint ω t) g) = K t
    rw [setIntegralCLM_apply]
    apply integral_congr_ae
    apply ae_restrict_of_ae
    filter_upwards [translate_ae (flowPoint ω t) g,
      (measurePreserving_add_right volume (flowPoint ω t)).quasiMeasurePreserving.ae hGae] with x hx hx'
    exact hx.trans hx'
  have hD (t : ℝ) : HasDerivAt (fun t => L (translate (flowPoint ω t) f)) (K t) t := by
    rw [← hEq]
    exact L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_translate_flow ω f g hg t)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t) hKi
  have h0 : translate (flowPoint ω 0) f = f := by
    have hz : flowPoint ω 0 = 0 := by funext j; simp [flowPoint]
    rw [hz]
    apply Lp.ext
    filter_upwards [translate_ae 0 f] with x hx
    simpa only [add_zero] using hx
  change (∫ t in (0:ℝ)..s, K t) =
    setIntegralCLM S hS (translate (flowPoint ω s) f) - setIntegralCLM S hS (translate (flowPoint ω 0) f) at hFTC
  rw [h0,setIntegralCLM_apply,setIntegralCLM_apply] at hFTC
  calc
    _ = (∫ x in S, translate (flowPoint ω s) f x) - ∫ x in S, f x := by
      rw [← integral_sub ((Lp.memLp _).integrable (by norm_num)).integrableOn
        ((Lp.memLp f).integrable (by norm_num)).integrableOn]
      apply integral_congr_ae
      exact ae_restrict_of_ae ((translate_ae (flowPoint ω s) f).mono fun x hx => congrArg (fun z : ℂ => z-f x) hx.symm)
    _ = (∫ t in (0:ℝ)..s, K t) := hFTC.symm
    _ = _ := intervalIntegral_integral_swap hProdS


end PeriodicAcoustic.Remark053
