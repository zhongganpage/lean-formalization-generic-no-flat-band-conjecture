import PeriodicAcoustic.R068RiccatiConcavity
import Mathlib.Analysis.Normed.Group.Continuity

/-! Stability of positive scalar exponents and transfer of a calibration
on nearby simultaneous spectral labels to the classical shell. -/

noncomputable section

open MeasureTheory Filter
open scoped Interval Topology

namespace PeriodicAcoustic.Remark068

private theorem riccati_continuous {σ : ℝ} {V r : ℝ → ℝ}
    (hr : PositivePeriodicRiccati σ V r) : Continuous r :=
  continuous_iff_continuousAt.mpr fun t => (hr.hasDeriv t).continuousAt

theorem positivePeriodicRiccati_mono {σ : ℝ} (hσ : 0 < σ)
    {V W r q : ℝ → ℝ} (hV : Continuous V) (hW : Continuous W) (hVW : V ≤ W)
    (hr : PositivePeriodicRiccati σ V r) (hq : PositivePeriodicRiccati σ W q) :
    r ≤ q := by
  intro x
  apply sub_nonneg.mp
  have hd (t : ℝ) : HasDerivAt (fun s => q s - r s)
      (((r t + q t)*(q t-r t) - (W t-V t))/σ) t := by
    have hEq : (q t^2-W t)/σ - (r t^2-V t)/σ =
        ((r t+q t)*(q t-r t)-(W t-V t))/σ := by ring
    rw [← hEq]
    exact (hq.hasDeriv t).sub (hr.hasDeriv t)
  exact periodic_dampedSolution_nonneg hσ
    ((riccati_continuous hr).add (riccati_continuous hq))
    (fun t => add_pos (hr.pos t) (hq.pos t)) (hW.sub hV)
    (fun t => sub_nonneg.mpr (hVW t))
    (fun t => by simp only [hq.periodic t,hr.periodic t]) hd x

theorem positivePeriodicRiccati_lower {σ m : ℝ} (hσ : 0 < σ) (hm : 0 < m)
    {V r : ℝ → ℝ} (hV : Continuous V) (hLow : ∀ t, m^2 ≤ V t)
    (hr : PositivePeriodicRiccati σ V r) : ∀ t, m ≤ r t := by
  let q : ℝ → ℝ := fun _ => m
  have hq : PositivePeriodicRiccati σ (fun _ => m^2) q := by
    refine ⟨fun _ => hm,fun _ => rfl,fun t => ?_⟩
    simpa [q] using hasDerivAt_const t m
  exact positivePeriodicRiccati_mono hσ continuous_const hV hLow hq hr

private theorem riccati_sub_upper {σ m δ : ℝ} (hσ : 0 < σ) (hm : 0 < m) (hδ : 0 ≤ δ)
    {V W r q : ℝ → ℝ} (hV : Continuous V) (hW : Continuous W)
    (hr : PositivePeriodicRiccati σ V r) (hq : PositivePeriodicRiccati σ W q)
    (hR : ∀ t, m ≤ r t) (hQ : ∀ t, m ≤ q t) (hW₁ : ∀ t, V t - W t ≤ δ)
    (t : ℝ) : r t - q t ≤ δ/(2*m) := by
  let a (s : ℝ) := r s+q s
  let c : ℝ := δ/(2*m)
  have hc : 0 ≤ c := div_nonneg hδ (by positivity)
  have hDen : 2*m ≠ 0 := by positivity
  have hC : (2*m)*c = δ := by dsimp [c]; field_simp
  let f (s : ℝ) := a s*c - (V s-W s)
  let w (s : ℝ) := c - (r s-q s)
  have hF (s : ℝ) : 0 ≤ f s := by
    apply sub_nonneg.mpr
    calc
      V s-W s ≤ δ := hW₁ s
      _ = (2*m)*c := hC.symm
      _ ≤ a s*c := mul_le_mul_of_nonneg_right (by dsimp [a]; linarith [hR s,hQ s]) hc
  have hd (s : ℝ) : HasDerivAt w ((a s*w s - f s)/σ) s := by
    have hEq : 0-((r s^2-V s)/σ-(q s^2-W s)/σ) = (a s*w s-f s)/σ := by
      dsimp only [a,w,f]
      ring
    rw [← hEq]
    exact (hasDerivAt_const s c).sub ((hr.hasDeriv s).sub (hq.hasDeriv s))
  exact sub_nonneg.mp (periodic_dampedSolution_nonneg hσ
    ((riccati_continuous hr).add (riccati_continuous hq))
    (fun s => add_pos (hr.pos s) (hq.pos s))
    (((riccati_continuous hr).add (riccati_continuous hq)).mul continuous_const |>.sub (hV.sub hW))
    hF (fun s => by simp [w,hr.periodic s,hq.periodic s]) hd t)

/-- The one-period exponent is Lipschitz in a uniform waveform norm on
any fixed positive floor for the waveforms. -/
theorem riccatiExponent_lipschitz_of_uniform_floor {σ m δ : ℝ}
    (hσ : 0 < σ) (hm : 0 < m) (hδ : 0 ≤ δ)
    {V W r q : ℝ → ℝ} (hV : Continuous V) (hW : Continuous W)
    (hVfloor : ∀ t, m^2 ≤ V t) (hWfloor : ∀ t, m^2 ≤ W t)
    (hr : PositivePeriodicRiccati σ V r) (hq : PositivePeriodicRiccati σ W q)
    (hDiff : ∀ t, |V t-W t| ≤ δ) :
    |riccatiExponent r - riccatiExponent q| ≤ δ/(2*m) := by
  have hrLow := positivePeriodicRiccati_lower hσ hm hV hVfloor hr
  have hqLow := positivePeriodicRiccati_lower hσ hm hW hWfloor hq
  have hPoint (t : ℝ) : |r t-q t| ≤ δ/(2*m) := by
    apply abs_le.mpr
    constructor
    · have h := riccati_sub_upper hσ hm hδ hW hV hq hr hqLow hrLow
        (fun s => (le_abs_self (W s-V s)).trans (by rw [abs_sub_comm]; exact hDiff s)) t
      linarith
    · exact riccati_sub_upper hσ hm hδ hV hW hr hq hrLow hqLow
        (fun s => (le_abs_self _).trans (hDiff s)) t
  have hC := (riccati_continuous hr).sub (riccati_continuous hq)
  rw [riccatiExponent,riccatiExponent,← intervalIntegral.integral_sub
    ((riccati_continuous hr).intervalIntegrable 0 1) ((riccati_continuous hq).intervalIntegrable 0 1)]
  calc
    _ ≤ ∫ t in (0:ℝ)..1, |r t-q t| :=
      intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ _ in (0:ℝ)..1, δ/(2*m) :=
      intervalIntegral.integral_mono_on zero_le_one (hC.abs.intervalIntegrable 0 1)
        (continuous_const.intervalIntegrable 0 1) (fun t _ => hPoint t)
    _ = _ := by simp

/-- A uniform spectral calibration on all nearby labels has the same limit
at every shell point when simultaneous scaled eigenvalues approach each
symbol tuple. The tested neighbourhood includes label-0 errors `ε n`. -/
theorem common_exponent_of_nearby_joint_labels
    {X J ι : Type*} (j₀ : J) (s : X → J → ℝ) (hs : ∀ x, s x j₀ = 1)
    (g : (J → ℝ) → ℝ) (hg : ∀ x, ContinuousAt g (s x))
    (eigenvalue : ℕ → ι → J → ℝ) (ε δ ν : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hε : Tendsto ε atTop (𝓝 0)) (hδ : Tendsto δ atTop (𝓝 0))
    (hNear : ∀ x, ∀ᶠ n in atTop, ∃ i, ∀ j, |eigenvalue n i j-s x j| ≤ ε n)
    (hCal : ∀ᶠ n in atTop, ∀ i, |eigenvalue n i j₀-1| ≤ ε n →
      |g (eigenvalue n i)-ν n| ≤ C*|eigenvalue n i j₀-1| + δ n) :
    ∀ x y, g (s x) = g (s y) := by
  classical
  have hConverges (x : X) : Tendsto ν atTop (𝓝 (g (s x))) := by
    let Near (n : ℕ) := ∃ i, ∀ j, |eigenvalue n i j-s x j| ≤ ε n
    let L (n : ℕ) := if h : Near n then eigenvalue n h.choose else s x
    have hL : Tendsto L atTop (𝓝 (s x)) := by
      apply tendsto_pi_nhds.mpr
      intro j
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      apply squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) _ hε
      filter_upwards [hNear x] with n hn
      change Near n at hn
      rw [show L n = eigenvalue n hn.choose from dite_eq_left hn, Real.norm_eq_abs]
      exact hn.choose_spec j
    have hErrors : Tendsto (fun n => ν n-g (L n)) atTop (𝓝 0) := by
      apply squeeze_zero_norm' _ (show Tendsto (fun n => C*ε n + δ n) atTop (𝓝 0) from
        by simpa using (hε.const_mul C).add hδ)
      filter_upwards [hNear x,hCal] with n hn hcal
      change Near n at hn
      rw [Real.norm_eq_abs,abs_sub_comm,show L n = eigenvalue n hn.choose from dite_eq_left hn]
      have hb := hn.choose_spec j₀
      rw [hs x] at hb
      exact (hcal hn.choose hb).trans (add_le_add (mul_le_mul_of_nonneg_left hb hC) le_rfl)
    simpa only [Function.comp_apply,sub_add_cancel,zero_add] using hErrors.add ((hg x).tendsto.comp hL)
  exact fun x y => tendsto_nhds_unique (hConverges x) (hConverges y)

end PeriodicAcoustic.Remark068
