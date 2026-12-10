import PeriodicAcoustic.R053FlowPrimitive

/-! Absolutely continuous representatives of directional Fourier graph vectors. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ENNReal Interval

namespace PeriodicAcoustic.Remark053

attribute [local instance] circleHaarMeasureSpace
local instance : (volume : Measure UnitAddCircle).IsAddHaarMeasure :=
  inferInstanceAs AddCircle.haarAddCircle.IsAddHaarMeasure

/-- Null torus sets meet almost every translated orbit on a null time set. -/
theorem ae_along_flow_of_ae {d : Type*} [Fintype d] (ω : d → ℝ) {P : UnitAddTorus d → Prop}
    (hP : ∀ᵐ x ∂(volume : Measure (UnitAddTorus d)), P x) :
    ∀ᵐ x ∂(volume : Measure (UnitAddTorus d)), ∀ᵐ t : ℝ, P (x+flowPoint ω t) := by
  let μ := (volume : Measure (UnitAddTorus d))
  have h1 : ∀ᵐ z ∂(volume : Measure ℝ).prod μ, P z.2 :=
    Measure.quasiMeasurePreserving_snd.ae hP
  have h2 : ∀ᵐ z ∂(volume : Measure ℝ).prod μ, P (z.2+flowPoint ω z.1) :=
    (flow_shear_preserving ω volume μ).quasiMeasurePreserving.ae h1
  have hs : MeasurePreserving Prod.swap (μ.prod (volume : Measure ℝ)) (volume.prod μ) :=
    Measure.measurePreserving_swap
  exact Measure.ae_ae_of_ae_prod (hs.quasiMeasurePreserving.ae h2)

private theorem flow_map_measurable {d : Type*} [Fintype d] (ω : d → ℝ) :
    Measurable (fun z : UnitAddTorus d × ℝ => z.1 + flowPoint ω z.2) :=
  measurable_fst.add ((continuous_flowPoint ω).measurable.comp measurable_snd)

private theorem stronglyMeasurable_flow_intervalIntegral {d : Type*} [Fintype d]
    (ω : d → ℝ) (G : UnitAddTorus d → ℂ) (hG : StronglyMeasurable G) :
    StronglyMeasurable (fun z : UnitAddTorus d × ℝ => ∫ r in (0:ℝ)..z.2, G (z.1+flowPoint ω r)) := by
  let S : Set ((UnitAddTorus d × ℝ) × ℝ) := {z | z.2 ∈ uIoc 0 z.1.2}
  have hS : MeasurableSet S := by
    change MeasurableSet {z : (UnitAddTorus d × ℝ) × ℝ |
      min 0 z.1.2 < z.2 ∧ z.2 ≤ max 0 z.1.2}
    exact (measurableSet_lt (measurable_const.min measurable_fst.snd) measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_const.max measurable_fst.snd))
  let H (z : (UnitAddTorus d × ℝ) × ℝ) := G (z.1.1+flowPoint ω z.2)
  have hH : StronglyMeasurable H :=
    hG.comp_measurable (measurable_fst.fst.add ((continuous_flowPoint ω).measurable.comp measurable_snd))
  have hI := (hH.indicator hS).integral_prod_right' (ν := (volume : Measure ℝ))
  have hSign : StronglyMeasurable (fun z : UnitAddTorus d × ℝ => if (0 : ℝ) ≤ z.2 then (1:ℝ) else -1) := by
    refine stronglyMeasurable_const.piecewise ?_ stronglyMeasurable_const
    exact measurableSet_le measurable_const measurable_snd
  have he (z : UnitAddTorus d × ℝ) :
      (∫ r : ℝ, S.indicator H (z,r)) = ∫ r in uIoc 0 z.2, G (z.1+flowPoint ω r) := by
    rw [← integral_indicator measurableSet_uIoc]
    apply integral_congr_ae
    exact Eventually.of_forall fun r => by
      by_cases hr : r ∈ uIoc 0 z.2
      · have hm : (z,r) ∈ S := hr
        simp [H,hr,hm]
      · have hm : (z,r) ∉ S := hr
        simp [H,hr,hm]
  have hEq : ((fun z : UnitAddTorus d × ℝ => if (0 : ℝ) ≤ z.2 then (1:ℝ) else -1) •
      fun z => ∫ r : ℝ, S.indicator H (z,r)) =
      fun z : UnitAddTorus d × ℝ => ∫ r in (0:ℝ)..z.2, G (z.1+flowPoint ω r) := by
    funext z
    change (if (0 : ℝ) ≤ z.2 then (1 : ℝ) else -1) • (∫ r : ℝ, S.indicator H (z,r)) = _
    rw [he,intervalIntegral.intervalIntegral_eq_integral_uIoc]
  rw [← hEq]
  exact hSign.smul hI

theorem ae_flow_intervalIntegrable {d : Type*} [Fintype d] (ω : d → ℝ)
    (G : UnitAddTorus d → ℂ) (hG : Integrable G volume) :
    ∀ᵐ x ∂(volume : Measure (UnitAddTorus d)), ∀ a b : ℝ,
      IntervalIntegrable (fun t => G (x+flowPoint ω t)) volume a b := by
  have h (n : ℕ) : ∀ᵐ x ∂(volume : Measure (UnitAddTorus d)),
      Integrable (fun t => G (x+flowPoint ω t)) (volume.restrict (uIoc (-(n:ℝ)) n)) :=
    (integrable_flow_pullback ω G hG (-(n:ℝ)) n).prod_left_ae
  filter_upwards [ae_all_iff.mpr h] with x hx a b
  obtain ⟨n,hn⟩ := exists_nat_gt (max |a| |b|)
  apply intervalIntegrable_iff.mpr
  apply (hx n).mono_measure
  apply Measure.restrict_mono _ le_rfl
  rw [uIoc_of_le ((neg_nonpos.mpr (Nat.cast_nonneg n)).trans (Nat.cast_nonneg n) : -(n:ℝ) ≤ (n:ℝ))]
  exact Ioc_subset_Ioc
    (le_min (by have h := (le_max_left |a| |b|).trans_lt hn; linarith only [h,neg_le_abs a])
      (by have h := (le_max_right |a| |b|).trans_lt hn; linarith only [h,neg_le_abs b]))
    (max_le ((le_abs_self a).trans ((le_max_left |a| |b|).trans hn.le))
      ((le_abs_self b).trans ((le_max_right |a| |b|).trans hn.le)))

private theorem ac_of_real_imag {U : ℝ → ℂ} {a b : ℝ}
    (hre : AbsolutelyContinuousOnInterval (fun t => (U t).re) a b)
    (him : AbsolutelyContinuousOnInterval (fun t => (U t).im) a b) :
    AbsolutelyContinuousOnInterval U a b := by
  rw [absolutelyContinuousOnInterval_iff] at hre him ⊢
  intro ε hε
  obtain ⟨δr,hδr,hr⟩ := hre (ε/2) (by positivity)
  obtain ⟨δi,hδi,hi⟩ := him (ε/2) (by positivity)
  refine ⟨min δr δi,lt_min hδr hδi,fun E hE hlen => ?_⟩
  calc
    _ ≤ ∑ i ∈ Finset.range E.1,
        (dist (U (E.2 i).1).re (U (E.2 i).2).re + dist (U (E.2 i).1).im (U (E.2 i).2).im) := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [dist_eq_norm,Real.norm_eq_abs,Complex.sub_re,Complex.sub_im] using
        Complex.norm_le_abs_re_add_abs_im (U (E.2 i).1-U (E.2 i).2)
    _ < _ := by
      rw [Finset.sum_add_distrib]
      have h₁ := hr E hE (hlen.trans_le (min_le_left _ _))
      have h₂ := hi E hE (hlen.trans_le (min_le_right _ _))
      linarith only [h₁,h₂]

private theorem ac_integral_from_zero {G : ℝ → ℂ}
    (hG : ∀ a b : ℝ, IntervalIntegrable G volume a b) (c : ℂ) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun t => c + ∫ r in (0:ℝ)..t, G r) a b := by
  have he : (fun t => c + ∫ r in (0:ℝ)..t, G r) =
      (fun _ => c + ∫ r in (0:ℝ)..a, G r) + fun t => ∫ r in a..t, G r := by
    funext t
    rw [Pi.add_apply,add_assoc,intervalIntegral.integral_add_adjacent_intervals (hG 0 a) (hG a t)]
  rw [he]
  have hC : ContDiffOn ℝ 1 (fun _ : ℝ => c + ∫ r in (0:ℝ)..a, G r) (uIcc a b) :=
    contDiff_const.contDiffOn
  apply hC.absolutelyContinuousOnInterval.add
  apply ac_of_real_imag
  · have h : IntervalIntegrable (fun r => (G r).re) volume a b :=
      ⟨Complex.reCLM.integrable_comp (hG a b).1, Complex.reCLM.integrable_comp (hG a b).2⟩
    have hEq : (fun t : ℝ => (∫ r in a..t, G r).re) = fun t : ℝ => ∫ r in a..t, (G r).re :=
      funext fun t => (intervalIntegral.intervalIntegral_re (hG a t)).symm
    rw [hEq]
    exact h.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  · have h : IntervalIntegrable (fun r => (G r).im) volume a b :=
      ⟨Complex.imCLM.integrable_comp (hG a b).1, Complex.imCLM.integrable_comp (hG a b).2⟩
    have hEq : (fun t : ℝ => (∫ r in a..t, G r).im) = fun t : ℝ => ∫ r in a..t, (G r).im :=
      funext fun t => (intervalIntegral.intervalIntegral_im (hG a t)).symm
    rw [hEq]
    exact h.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc

private theorem ae_hasDerivAt_integral_from_zero {G : ℝ → ℂ}
    (hG : ∀ a b : ℝ, IntervalIntegrable G volume a b) (c : ℂ) :
    ∀ᵐ t : ℝ, HasDerivAt (fun t => c + ∫ r in (0:ℝ)..t, G r) (G t) t := by
  have h (n : ℕ) : ∀ᵐ t : ℝ, t ∈ uIcc (-(n:ℝ)) n →
      HasDerivAt (fun t => c + ∫ r in (0:ℝ)..t, G r) (G t) t := by
    filter_upwards [(hG (-(n:ℝ)) n).ae_hasDerivAt_integral] with t ht hm
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h0 : 0 ∈ uIcc (-(n:ℝ)) n := by
      rw [uIcc_of_le ((neg_nonpos.mpr hn).trans hn)]
      exact ⟨neg_nonpos.mpr hn,hn⟩
    exact (ht hm 0 h0).const_add c
  filter_upwards [ae_all_iff.mpr h] with t ht
  obtain ⟨n,hn⟩ := exists_nat_gt |t|
  apply ht n
  rw [uIcc_of_le ((neg_nonpos.mpr (Nat.cast_nonneg n)).trans (Nat.cast_nonneg n) : -(n:ℝ) ≤ n)]
  exact ⟨by linarith only [hn,neg_le_abs t], (le_abs_self t).trans hn.le⟩

/-- Almost every translated orbit of a directional graph vector has an
absolutely continuous representative with the specified Fourier derivative.
The two physical endpoints are recovered at each prescribed displacement. -/
theorem ae_exists_flow_curve {d : Type*} [Fintype d] (ω : d → ℝ)
    (f g : TorusL2 d) (hg : ∀ n : d → ℤ, mFourierCoeff g n =
      ((directionFrequency ω n : ℂ)*Complex.I)*mFourierCoeff f n) (s : ℝ) :
    ∀ᵐ x ∂(volume : Measure (UnitAddTorus d)),
      ∃ U : ℝ → ℂ, (∀ a b, AbsolutelyContinuousOnInterval U a b) ∧
        U 0 = f x ∧ U s = f (x+flowPoint ω s) ∧
        (∀ᵐ t : ℝ, U t = f (x+flowPoint ω t)) ∧
        (∀ᵐ t : ℝ, HasDerivAt U (g (x+flowPoint ω t)) t) := by
  let μ := (volume : Measure (UnitAddTorus d))
  let mf := (Lp.memLp f).aestronglyMeasurable
  let mg := (Lp.memLp g).aestronglyMeasurable
  let F := mf.mk f
  let G := mg.mk g
  have hFae : f =ᵐ[μ] F := mf.ae_eq_mk
  have hGae : g =ᵐ[μ] G := mg.ae_eq_mk
  have hFs : StronglyMeasurable F := mf.stronglyMeasurable_mk
  have hGs : StronglyMeasurable G := mg.stronglyMeasurable_mk
  let U (x : UnitAddTorus d) (t : ℝ) := F x + ∫ r in (0:ℝ)..t, G (x+flowPoint ω r)
  have hMeas : MeasurableSet {z : UnitAddTorus d × ℝ |
      U z.1 z.2 = F (z.1+flowPoint ω z.2)} := by
    exact measurableSet_eq_fun
      ((hFs.comp_measurable measurable_fst).add (stronglyMeasurable_flow_intervalIntegral ω G hGs)).measurable
      ((hFs.comp_measurable (flow_map_measurable ω)).measurable)
  have hforall (t : ℝ) : ∀ᵐ x ∂μ, U x t = F (x+flowPoint ω t) := by
    filter_upwards [ae_flow_sub_eq_integral ω f g hg G hGae t,hFae,
      (measurePreserving_add_right μ (flowPoint ω t)).quasiMeasurePreserving.ae hFae] with x hx h0 h1
    dsimp only [U]
    rw [← h0, ← h1, ← hx]
    ring
  have hAsc : ∀ᵐ x ∂μ, ∀ᵐ t : ℝ, U x t = F (x+flowPoint ω t) :=
    (Measure.ae_ae_comm hMeas).mpr (Eventually.of_forall hforall)
  have hGi : Integrable G μ := ((Lp.memLp g).integrable (by norm_num)).congr hGae
  filter_upwards [ae_flow_intervalIntegrable ω G hGi,hFae,
    ae_flow_sub_eq_integral ω f g hg G hGae s,
    hAsc,ae_along_flow_of_ae ω hFae,ae_along_flow_of_ae ω hGae] with x hI hF hs hA hAF hAG
  refine ⟨U x,fun a b => ac_integral_from_zero hI _ a b,?_,?_,?_,?_⟩
  · simpa [U] using hF.symm
  · change F x + (∫ r in (0:ℝ)..s, G (x+flowPoint ω r)) = _
    rw [← hF, ← hs]
    ring
  · filter_upwards [hA,hAF] with t ha hf'
    exact ha.trans hf'.symm
  · filter_upwards [ae_hasDerivAt_integral_from_zero hI (F x),hAG] with t ht ht'
    exact ht' ▸ ht


end PeriodicAcoustic.Remark053
