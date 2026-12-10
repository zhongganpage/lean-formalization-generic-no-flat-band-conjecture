import PeriodicAcoustic.Class540ExactResistances
import PeriodicAcoustic.Class540HarmonicGap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The two endpoint resistances in the fixed-ratio Class 540 limit. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace PeriodicAcoustic.Class540

private def quadraticModel (a t : ℝ) : ℝ :=
  a*Real.cos (Real.pi*t)^2+Real.sin (Real.pi*t)^2

private theorem quadraticModel_pos {a : ℝ} (ha : 0 < a) (t : ℝ) : 0 < quadraticModel a t := by
  have h : min a 1 ≤ quadraticModel a t := by
    calc
      _ = min a 1*(Real.cos (Real.pi*t)^2+Real.sin (Real.pi*t)^2) := by
        rw [add_comm,Real.sin_sq_add_cos_sq,mul_one]
      _ ≤ _ := by
        rw [mul_add,quadraticModel]
        exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
          (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (min_le_right a 1) (sq_nonneg (Real.sin (Real.pi*t))))
  exact (lt_min ha zero_lt_one).trans_le h

private theorem cos_pos_of_mem_half {t T : ℝ} (hT : T < 1/2) (ht : t ∈ Icc 0 T) :
    0 < Real.cos (Real.pi*t) := by
  have hpos := mul_nonneg Real.pi_pos.le ht.1
  have hlt := mul_lt_mul_of_pos_left (ht.2.trans_lt hT) Real.pi_pos
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith⟩

private theorem quadraticModel_resistance {a T : ℝ} (ha : 0 < a) (hT₀ : 0 ≤ T) (hT : T < 1/2) :
    (∫ t in (0:ℝ)..T, (quadraticModel a t)⁻¹) =
      (Real.pi*Real.sqrt a)⁻¹*Real.arctan (Real.tan (Real.pi*T)/Real.sqrt a) := by
  let b := Real.sqrt a
  have hb : 0 < b := Real.sqrt_pos.mpr ha
  have hb2 : b^2 = a := Real.sq_sqrt ha.le
  let F (t : ℝ) := (Real.pi*b)⁻¹*Real.arctan (Real.tan (Real.pi*t)/b)
  have hFTC (t : ℝ) (ht : t ∈ uIcc 0 T) : HasDerivAt F (quadraticModel a t)⁻¹ t := by
    rw [uIcc_of_le hT₀] at ht
    have hc := cos_pos_of_mem_half hT ht
    have hmul : HasDerivAt (fun s : ℝ => Real.pi*s) Real.pi t := by
      simpa only [mul_one,id_eq] using (hasDerivAt_id t).const_mul Real.pi
    have htan := ((Real.hasDerivAt_tan hc.ne').comp t hmul).div_const b
    have hA := ((Real.hasDerivAt_arctan' (Real.tan (Real.pi*t)/b)).comp t htan).const_mul (Real.pi*b)⁻¹
    have he : (Real.pi*b)⁻¹*((1+(Real.tan (Real.pi*t)/b)^2)⁻¹*(1/Real.cos (Real.pi*t)^2*Real.pi/b)) =
        (quadraticModel a t)⁻¹ := by
      rw [← hb2,quadraticModel,Real.tan_eq_sin_div_cos]
      have hden : 0 < 1+(Real.sin (Real.pi*t)/Real.cos (Real.pi*t)/b)^2 := by positivity
      have hQ : 0 < b^2*Real.cos (Real.pi*t)^2+Real.sin (Real.pi*t)^2 := by positivity
      field_simp [Real.pi_ne_zero,hb.ne',hc.ne',hden.ne',hQ.ne']
    rw [← he]
    exact hA
  have hcont : Continuous (fun t => (quadraticModel a t)⁻¹) := by
    apply Continuous.inv₀ _ (fun t => (quadraticModel_pos ha t).ne')
    unfold quadraticModel
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFTC (hcont.intervalIntegrable _ _)]
  simp [F,b]

private theorem sqrt_tendsto_zero_right : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝 0) := by
  simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds

private theorem eventually_pos_right : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), 0 < ε :=
  eventually_mem_nhdsWithin

private theorem sqrt_mul_tendsto_zero_right {p : ℝ} :
    Tendsto (fun ε => Real.sqrt (p*ε)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hm : Continuous (fun ε : ℝ => p*ε) := continuous_const.mul continuous_id
  have hh : Continuous (fun ε : ℝ => Real.sqrt (p*ε)) := Real.continuous_sqrt.comp hm
  simpa only [mul_zero,Real.sqrt_zero] using (hh.tendsto 0).mono_left nhdsWithin_le_nhds

private theorem quadraticModel_scaled_limit {p T : ℝ} (hp : 0 < p) (hT₀ : 0 < T) (hT : T < 1/2) :
    Tendsto (fun ε => Real.sqrt ε * ∫ t in (0:ℝ)..T, (quadraticModel (p*ε) t)⁻¹)
      (𝓝[>] (0:ℝ)) (𝓝 ((2*Real.sqrt p)⁻¹)) := by
  have htan : 0 < Real.tan (Real.pi*T) := by
    apply Real.tan_pos_of_pos_of_lt_pi_div_two (mul_pos Real.pi_pos hT₀)
    have := mul_lt_mul_of_pos_left hT Real.pi_pos
    linarith
  have hsqrt : Tendsto (fun ε => Real.sqrt (p*ε)) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr ⟨sqrt_mul_tendsto_zero_right,?_⟩
    filter_upwards [eventually_pos_right] with ε hε
    exact Real.sqrt_pos.mpr (mul_pos hp hε)
  have hparam : Tendsto (fun ε => Real.tan (Real.pi*T)/Real.sqrt (p*ε)) (𝓝[>] (0:ℝ)) atTop := by
    simpa only [div_eq_mul_inv,Pi.inv_apply] using hsqrt.inv_tendsto_nhdsGT_zero.const_mul_atTop htan
  have hlim := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hparam
  have hscaled := hlim.const_mul ((Real.pi*Real.sqrt p)⁻¹)
  have hval : (Real.pi*Real.sqrt p)⁻¹*(Real.pi/2) = (2*Real.sqrt p)⁻¹ := by
    field_simp [Real.pi_ne_zero,(Real.sqrt_pos.mpr hp).ne']
  rw [hval] at hscaled
  apply hscaled.congr'
  filter_upwards [eventually_pos_right] with ε hε
  rw [quadraticModel_resistance (mul_pos hp hε) hT₀.le hT]
  rw [← mul_assoc]
  congr 1
  rw [Real.sqrt_mul hp.le]
  field_simp [Real.pi_ne_zero,(Real.sqrt_pos.mpr hp).ne',(Real.sqrt_pos.mpr hε).ne']

/-- The literal axial quartic, with the two minimum depths given as fixed
multiples of `ε`. Reflecting halfway interchanges these multiples. -/
def resistanceQuartic (p q ε t : ℝ) : ℝ :=
  p*ε*Real.cos (Real.pi*t)^4+q*ε*Real.sin (Real.pi*t)^4+
    (1+2*ε)*Real.cos (Real.pi*t)^2*Real.sin (Real.pi*t)^2

private theorem resistanceQuartic_pos {p q ε : ℝ} (hp : 0 < p) (hq : 0 < q) (hε : 0 < ε) (t : ℝ) :
    0 < resistanceQuartic p q ε t := by
  unfold resistanceQuartic
  have hz : 0 ≤ (1+2*ε)*Real.cos (Real.pi*t)^2*Real.sin (Real.pi*t)^2 := by positivity
  by_cases hc : Real.cos (Real.pi*t) = 0
  · have hs : Real.sin (Real.pi*t) ≠ 0 := by
      intro he
      have ht := Real.sin_sq_add_cos_sq (Real.pi*t)
      simp [hc,he] at ht
    exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (by positivity) (by positivity)) hz
  · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (by positivity) (by positivity)) hz

private theorem quartic_model_inv_diff {p q ε s c m : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hs : 0 ≤ s) (hc : 0 ≤ c) (hsc : s+c = 1)
    (hm : 0 < m) (hm₁ : m ≤ 1) (hmc : m ≤ c) (hmp : m ≤ p*c^2) :
    |(p*ε*c^2+q*ε*s^2+(1+2*ε)*c*s)⁻¹ - (p*ε*c+s)⁻¹| ≤ (q+p+3)/m^2 := by
  let K := q+p+3
  let A := p*ε*c^2+q*ε*s^2+(1+2*ε)*c*s
  let B := p*ε*c+s
  have hc₁ : c ≤ 1 := by linarith only [hsc,hs]
  have hc' : c^2 ≤ c := by nlinarith only [mul_nonneg hc (sub_nonneg.mpr hc₁)]
  have hlowA : m*(ε+s) ≤ A := by
    have h₁ := mul_le_mul_of_nonneg_right hmp hε.le
    have h₂ := mul_le_mul_of_nonneg_right hmc hs
    have h₃ : 0 ≤ q*ε*s^2 := by positivity
    have h₄ : 0 ≤ 2*ε*c*s := by positivity
    unfold A
    linarith only [h₁,h₂,h₃,h₄]
  have hlowB : m*(ε+s) ≤ B := by
    have hpc := hmp.trans (mul_le_mul_of_nonneg_left hc' hp.le)
    have h₁ := mul_le_mul_of_nonneg_right hpc hε.le
    have h₂ := mul_le_mul_of_nonneg_right hm₁ hs
    unfold B
    linarith only [h₁,h₂]
  have hbase : 0 < m*(ε+s) := mul_pos hm (add_pos_of_pos_of_nonneg hε hs)
  have hA := hbase.trans_le hlowA
  have hB := hbase.trans_le hlowB
  have hΔ : A-B = (q*ε-1)*s^2+(2-p)*ε*c*s := by
    dsimp only [A,B]
    linear_combination (p*ε*c+s)*(hsc)
  have hqε : |q*ε-1| ≤ q+1 := by
    have ht := abs_sub_le (q*ε) 0 1
    rw [sub_zero,zero_sub,abs_neg,abs_one,abs_of_nonneg (mul_nonneg hq.le hε.le)] at ht
    have he : q*ε ≤ q := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hε₁ hq.le
    linarith only [ht,he]
  have hp' : |2-p| ≤ 2+p := by
    have ht := abs_sub_le (2:ℝ) 0 p
    simpa [abs_of_nonneg hp.le] using ht
  have hsSq : s^2 ≤ (ε+s)^2 := by nlinarith only [sq_nonneg ε,mul_nonneg hε.le hs]
  have hεs : ε*s ≤ (ε+s)^2 := by nlinarith only [sq_nonneg ε,sq_nonneg s,mul_nonneg hε.le hs]
  have hbound : |A-B| ≤ K*(ε+s)^2 := by
    rw [hΔ]
    calc
      _ ≤ |(q*ε-1)*s^2| + |(2-p)*ε*c*s| := abs_add_le ..
      _ = |q*ε-1| * s^2 + |2-p| * ε*c*s := by
        simp only [abs_mul,abs_of_nonneg (sq_nonneg s),abs_of_nonneg hε.le,abs_of_nonneg hc,abs_of_nonneg hs]
      _ ≤ (q+1)*s^2+(2+p)*ε*1*s := by gcongr
      _ ≤ _ := by
        dsimp only [K]
        have h₁ := mul_le_mul_of_nonneg_left hsSq (show 0 ≤ q+1 by positivity)
        have h₂ := mul_le_mul_of_nonneg_left hεs (show 0 ≤ 2+p by positivity)
        linarith only [h₁,h₂]
  have hfrac : A⁻¹-B⁻¹ = (B-A)/(A*B) := by field_simp [hA.ne',hB.ne']
  change |A⁻¹-B⁻¹| ≤ _
  rw [hfrac,abs_div,abs_of_pos (mul_pos hA hB),abs_sub_comm]
  apply (div_le_iff₀ (mul_pos hA hB)).mpr
  have hprod := mul_le_mul hlowA hlowB hbase.le hA.le
  have hscale := mul_le_mul_of_nonneg_left hprod (show 0 ≤ K/m^2 by dsimp only [K]; positivity)
  have heq : K/m^2*(m*(ε+s)*(m*(ε+s))) = K*(ε+s)^2 := by
    field_simp [hm.ne']
  rw [heq] at hscale
  exact hbound.trans hscale

private theorem quartic_integral_diff_bound {p q T : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hT₀ : 0 ≤ T) (hT : T < 1/2) :
    ∃ K ≥ 0, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      |(∫ t in (0:ℝ)..T, (resistanceQuartic p q ε t)⁻¹) -
        (∫ t in (0:ℝ)..T, (quadraticModel (p*ε) t)⁻¹)| ≤ K*T := by
  let c₀ := Real.cos (Real.pi*T)^2
  let m := min 1 (min c₀ (p*c₀^2))
  have hc₀ : 0 < c₀ := sq_pos_of_pos (cos_pos_of_mem_half hT ⟨hT₀,le_rfl⟩)
  have hm : 0 < m := lt_min zero_lt_one (lt_min hc₀ (by positivity))
  refine ⟨(q+p+3)/m^2,by positivity,fun ε hε hε₁ => ?_⟩
  have hcontA : Continuous (fun t => (resistanceQuartic p q ε t)⁻¹) := by
    apply Continuous.inv₀ _ (fun t => (resistanceQuartic_pos hp hq hε t).ne')
    unfold resistanceQuartic
    fun_prop
  have hcontB : Continuous (fun t => (quadraticModel (p*ε) t)⁻¹) := by
    apply Continuous.inv₀ _ (fun t => (quadraticModel_pos (mul_pos hp hε) t).ne')
    unfold quadraticModel
    fun_prop
  rw [← intervalIntegral.integral_sub (hcontA.intervalIntegrable _ _) (hcontB.intervalIntegrable _ _)]
  rw [← Real.norm_eq_abs]
  suffices h : ‖∫ t in (0:ℝ)..T, (resistanceQuartic p q ε t)⁻¹ - (quadraticModel (p*ε) t)⁻¹‖ ≤
      ((q+p+3)/m^2)*|T-0| by simpa only [sub_zero,abs_of_nonneg hT₀] using h
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  rw [uIoc_of_le hT₀] at ht
  have hx : t ∈ Icc 0 T := ⟨ht.1.le,ht.2⟩
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hx.1)
    (by have := mul_lt_mul_of_pos_left hT Real.pi_pos; linarith [Real.pi_pos])
    (mul_le_mul_of_nonneg_left hx.2 Real.pi_pos.le)
  have hc : c₀ ≤ Real.cos (Real.pi*t)^2 := pow_le_pow_left₀ (cos_pos_of_mem_half hT ⟨hT₀,le_rfl⟩).le hcos 2
  have hmc : m ≤ Real.cos (Real.pi*t)^2 := ((min_le_right _ _).trans (min_le_left _ _)).trans hc
  have hmp : m ≤ p*(Real.cos (Real.pi*t)^2)^2 := by
    exact ((min_le_right _ _).trans (min_le_right _ _)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc₀.le hc 2) hp.le)
  rw [Real.norm_eq_abs]
  simpa only [quadraticModel,resistanceQuartic,← pow_mul,show (2:ℕ)*2=4 by decide] using
    quartic_model_inv_diff hp hq hε hε₁ (sq_nonneg (Real.sin (Real.pi*t))) (sq_nonneg (Real.cos (Real.pi*t)))
      (Real.sin_sq_add_cos_sq (Real.pi*t)) hm (min_le_left _ _) hmc hmp

/-- At a fixed interior point, the scaled left resistance depends only
on the depth of the left minimum. -/
theorem resistanceQuartic_scaled_limit {p q T : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hT₀ : 0 < T) (hT : T < 1/2) :
    Tendsto (fun ε => Real.sqrt ε * ∫ t in (0:ℝ)..T, (resistanceQuartic p q ε t)⁻¹)
      (𝓝[>] (0:ℝ)) (𝓝 ((2*Real.sqrt p)⁻¹)) := by
  obtain ⟨K,_,hK⟩ := quartic_integral_diff_bound hp hq hT₀.le hT
  let Q ε := ∫ t in (0:ℝ)..T, (resistanceQuartic p q ε t)⁻¹
  let B ε := ∫ t in (0:ℝ)..T, (quadraticModel (p*ε) t)⁻¹
  have herr : Tendsto (fun ε => Real.sqrt ε*(Q ε-B ε)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hu : Tendsto (fun ε => Real.sqrt ε*(K*T)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa only [zero_mul] using sqrt_tendsto_zero_right.mul_const (K*T)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun ε => norm_nonneg _) ?_
    have hlt : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), ε < 1 :=
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds
    filter_upwards [eventually_pos_right,hlt] with ε hε hε₁
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg ε)]
    exact mul_le_mul_of_nonneg_left (hK ε hε hε₁.le) (Real.sqrt_nonneg ε)
  have hlim := herr.add (quadraticModel_scaled_limit hp hT₀ hT)
  rw [zero_add] at hlim
  apply hlim.congr'
  exact Eventually.of_forall fun ε => by
    change Real.sqrt ε*(Q ε-B ε)+Real.sqrt ε*B ε = Real.sqrt ε*Q ε
    ring

private theorem lowerAxial_eq_resistanceQuartic (r ε t : ℝ) :
    lowerAxialConductivity ε (r*ε) t = resistanceQuartic 1 (1+r) ε t := by
  unfold lowerAxialConductivity resistanceQuartic
  linear_combination
    -ε*(1+Real.sin (Real.pi*t)^2+Real.cos (Real.pi*t)^2)*Real.sin_sq_add_cos_sq (Real.pi*t)

private theorem resistanceQuartic_half_reflect (p q ε t : ℝ) :
    resistanceQuartic p q ε (1/2-t) = resistanceQuartic q p ε t := by
  unfold resistanceQuartic
  rw [show Real.pi*(1/2-t) = Real.pi/2-Real.pi*t by ring,Real.cos_pi_div_two_sub,Real.sin_pi_div_two_sub]
  ring

/-- On the literal fixed-ratio path, the left endpoint has depth `ε`. -/
theorem lowerAxial_left_scaled_limit {r T : ℝ} (hr : 0 ≤ r) (hT₀ : 0 < T) (hT : T < 1/2) :
    Tendsto (fun ε => Real.sqrt ε * ∫ t in (0:ℝ)..T, (lowerAxialConductivity ε (r*ε) t)⁻¹)
      (𝓝[>] (0:ℝ)) (𝓝 (1/2)) := by
  simpa only [lowerAxial_eq_resistanceQuartic,Real.sqrt_one,mul_one,one_div] using
    resistanceQuartic_scaled_limit zero_lt_one (add_pos_of_pos_of_nonneg zero_lt_one hr) hT₀ hT

/-- The right endpoint has depth `(1+r)ε`. -/
theorem lowerAxial_right_scaled_limit {r T : ℝ} (hr : 0 ≤ r) (hT₀ : 0 < T) (hT : T < 1/2) :
    Tendsto (fun ε => Real.sqrt ε * ∫ t in T..1/2, (lowerAxialConductivity ε (r*ε) t)⁻¹)
      (𝓝[>] (0:ℝ)) (𝓝 ((2*Real.sqrt (1+r))⁻¹)) := by
  have hlen₀ : 0 < 1/2-T := sub_pos.mpr hT
  have hlen : 1/2-T < 1/2 := sub_lt_self _ hT₀
  apply (resistanceQuartic_scaled_limit (add_pos_of_pos_of_nonneg zero_lt_one hr) zero_lt_one hlen₀ hlen).congr'
  apply Eventually.of_forall
  intro ε
  apply congrArg (fun v : ℝ => Real.sqrt ε * v)
  rw [show (∫ t in T..1/2, (lowerAxialConductivity ε (r*ε) t)⁻¹) =
      ∫ t in (0:ℝ)..1/2-T, (lowerAxialConductivity ε (r*ε) (1/2-t))⁻¹ by
    have h := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := 1/2-T)
      (fun t => (lowerAxialConductivity ε (r*ε) t)⁻¹) (1/2)
    simpa only [sub_sub_cancel,sub_zero] using h.symm]
  simp_rw [lowerAxial_eq_resistanceQuartic,resistanceQuartic_half_reflect]

private theorem continuous_lowerAxialInv {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 < ε) :
    Continuous (fun t => (lowerAxialConductivity ε (r*ε) t)⁻¹) :=
  (continuous_lowerAxialConductivity ε (r*ε)).inv₀
    (fun t => (lowerAxialConductivity_pos hε (mul_nonneg hr hε.le) t).ne')

/-- The sum of the two limiting resistances on the half-cell. -/
theorem lowerAxial_half_scaled_limit {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun ε => Real.sqrt ε * intervalResistance (lowerAxialConductivity ε (r*ε)) 0 (1/2))
      (𝓝[>] (0:ℝ)) (𝓝 (1/2+(2*Real.sqrt (1+r))⁻¹)) := by
  apply ((lowerAxial_left_scaled_limit (T := 1/4) hr (by norm_num) (by norm_num)).add
    (lowerAxial_right_scaled_limit (T := 1/4) hr (by norm_num) (by norm_num))).congr'
  filter_upwards [eventually_pos_right] with ε hε
  change Real.sqrt ε*(∫ t in (0:ℝ)..1/4, (lowerAxialConductivity ε (r*ε) t)⁻¹)+
    Real.sqrt ε*(∫ t in (1/4:ℝ)..1/2, (lowerAxialConductivity ε (r*ε) t)⁻¹) =
      Real.sqrt ε*∫ t in (0:ℝ)..1/2, (lowerAxialConductivity ε (r*ε) t)⁻¹
  have hc := continuous_lowerAxialInv hr hε
  rw [← mul_add,intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]

/-- The resistance in parallel from the two ends of the half-cell. -/
private abbrev halfCellHarmonicDensity (r ε : ℝ) : ℝ → ℝ :=
  intervalHarmonicDensity (lowerAxialConductivity ε (r*ε)) 0 (1/2)

private theorem lowerAxial_harmonicDensity_scaled_limit {r T : ℝ} (hr : 0 ≤ r)
    (hT₀ : 0 < T) (hT : T < 1/2) :
    Tendsto (fun ε => Real.sqrt ε * halfCellHarmonicDensity r ε T)
      (𝓝[>] (0:ℝ)) (𝓝 ((2*(1+Real.sqrt (1+r)))⁻¹)) := by
  have hs : 0 < Real.sqrt (1+r) := Real.sqrt_pos.mpr (by linarith only [hr])
  have hd : 0 < 1/2+(2*Real.sqrt (1+r))⁻¹ := by positivity
  have h := ((lowerAxial_left_scaled_limit hr hT₀ hT).mul (lowerAxial_right_scaled_limit hr hT₀ hT)).div
    (lowerAxial_half_scaled_limit hr) hd.ne'
  have heq : (1/2*(2*Real.sqrt (1+r))⁻¹)/(1/2+(2*Real.sqrt (1+r))⁻¹) =
      (2*(1+Real.sqrt (1+r)))⁻¹ := by
    field_simp [hs.ne',hd.ne']
    ring
  rw [heq] at h
  apply h.congr'
  filter_upwards [eventually_pos_right] with ε hε
  let a := lowerAxialConductivity ε (r*ε)
  let s := Real.sqrt ε
  let L := intervalResistance a 0 T
  let R := intervalResistance a T (1/2)
  let D := intervalResistance a 0 (1/2)
  change s*L*(s*R)/(s*D) = s*(L*R/D)
  rw [show s*L*(s*R) = s*(s*(L*R)) by ring,
    mul_div_mul_left _ _ (Real.sqrt_pos.mpr hε).ne',mul_div_assoc]

/-- In the fixed-ratio limit, the integrated harmonic resistance has
leading term `1/(4(√ε+√α))`, expressed as a limit after multiplication
by `√ε`. -/
theorem lowerAxial_harmonicResistance_scaled_limit {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun ε => Real.sqrt ε * harmonicResistance ε (r*ε))
      (𝓝[>] (0:ℝ)) (𝓝 ((4*(1+Real.sqrt (1+r)))⁻¹)) := by
  let C := (1/2+(2*Real.sqrt (1+r))⁻¹+1)/4
  let F (ε t : ℝ) := Real.sqrt ε * halfCellHarmonicDensity r ε t
  let v := (2*(1+Real.sqrt (1+r)))⁻¹
  have hfmeas : ∀ᶠ ε in 𝓝[>] (0:ℝ), AEStronglyMeasurable (F ε) (volume.restrict (Ι (0:ℝ) (1/2))) := by
    filter_upwards [eventually_pos_right] with ε hε
    exact (continuous_const.mul (intervalHarmonicDensity_continuous (continuous_lowerAxialConductivity ε (r*ε))
      (lowerAxialConductivity_pos hε (mul_nonneg hr hε.le)) 0 (1/2))).aestronglyMeasurable
  have hdom : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ι (0:ℝ) (1/2) → ‖F ε t‖ ≤ C := by
    have hu := (lowerAxial_half_scaled_limit hr).eventually
      (gt_mem_nhds (lt_add_one (1/2+(2*Real.sqrt (1+r))⁻¹)))
    filter_upwards [eventually_pos_right,hu] with ε hε hcut
    apply Eventually.of_forall
    intro t ht
    rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at ht
    have hp := lowerAxialConductivity_pos hε (mul_nonneg hr hε.le)
    have hn := intervalHarmonicDensity_nonneg (fun x => (hp x).le) ht.1.le ht.2
    have hb := intervalHarmonicDensity_le_quarter (continuous_lowerAxialConductivity ε (r*ε)) hp
      (show (0:ℝ) < 1/2 by norm_num) t
    change ‖Real.sqrt ε*halfCellHarmonicDensity r ε t‖ ≤ C
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg ε) hn)]
    refine (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg ε)).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hcut.le (by norm_num)
  have hlim : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ι (0:ℝ) (1/2) →
      Tendsto (fun ε => F ε t) (𝓝[>] (0:ℝ)) (𝓝 v) := by
    have he : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ (1/2:ℝ) := by simp [ae_iff,measure_singleton]
    filter_upwards [he] with t hne ht
    rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at ht
    exact lowerAxial_harmonicDensity_scaled_limit hr ht.1 (lt_of_le_of_ne ht.2 hne)
  have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (F := F) (f := fun _ => v) (fun _ => C) hfmeas hdom (continuous_const.intervalIntegrable _ _) hlim
  have hval : (∫ _ in (0:ℝ)..1/2, v) = (4*(1+Real.sqrt (1+r)))⁻¹ := by
    rw [intervalIntegral.integral_const]
    simp only [sub_zero,smul_eq_mul,v,mul_inv_rev]
    ring
  rw [hval] at h
  apply h.congr'
  exact Eventually.of_forall fun ε => by
    simp only [F,halfCellHarmonicDensity,harmonicResistance,intervalHarmonicResistance,intervalIntegral.integral_const_mul]

end PeriodicAcoustic.Class540
