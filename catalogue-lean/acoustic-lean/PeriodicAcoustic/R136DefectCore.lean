import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Compact minimax and the sublevel-to-tube implication in Remark 136. -/

noncomputable section
open Set MeasureTheory

namespace PeriodicAcoustic.Remark136

def phaseMaximum {A P : Type*} (gap : A → ℝ → P → ℝ) (a : A) (e : ℝ) : ℝ :=
  sSup (Set.range (gap a e))

def spectralDefect {A P : Type*} (gap : A → ℝ → P → ℝ) (H : ℝ) (a : A) : ℝ :=
  sInf (phaseMaximum gap a '' Set.Icc 0 H)

theorem spectralDefect_nonneg_and_zero_iff {A P : Type*} [TopologicalSpace P]
    [CompactSpace P] [Nonempty P] (gap : A → ℝ → P → ℝ) (a : A) {H : ℝ} (hH : 0 ≤ H)
    (hphase : ∀ e ∈ Set.Icc 0 H, Continuous (gap a e))
    (henergy : ContinuousOn (phaseMaximum gap a) (Set.Icc 0 H))
    (hnonneg : ∀ e ∈ Set.Icc 0 H, ∀ k, 0 ≤ gap a e k) :
    0 ≤ spectralDefect gap H a ∧
      (spectralDefect gap H a = 0 ↔ ∃ e ∈ Set.Icc 0 H, ∀ k, gap a e k = 0) := by
  have hmax (e : ℝ) (he : e ∈ Set.Icc 0 H) :
      ∃ k, phaseMaximum gap a e = gap a e k ∧ ∀ k', gap a e k' ≤ gap a e k := by
    obtain ⟨k,_,hk⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty (hphase e he).continuousOn
    have hk' (k' : P) : gap a e k' ≤ gap a e k := hk (by trivial)
    have ht : IsGreatest (Set.range (gap a e)) (gap a e k) :=
      ⟨⟨k,rfl⟩, by rintro _ ⟨k',rfl⟩; exact hk' k'⟩
    exact ⟨k,ht.csSup_eq,hk'⟩
  obtain ⟨e,he,hem⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hH) henergy
  have him : IsLeast (phaseMaximum gap a '' Set.Icc 0 H) (phaseMaximum gap a e) :=
    ⟨⟨e,he,rfl⟩, by rintro _ ⟨e',he',rfl⟩; exact hem he'⟩
  have hd : spectralDefect gap H a = phaseMaximum gap a e := him.csInf_eq
  obtain ⟨k,hk,hkall⟩ := hmax e he
  have hp : 0 ≤ spectralDefect gap H a := by rw [hd,hk]; exact hnonneg e he k
  refine ⟨hp,?_⟩
  constructor
  · intro h
    rw [hd,hk] at h
    exact ⟨e,he,fun j => le_antisymm (h ▸ hkall j) (hnonneg e he j)⟩
  · rintro ⟨e',he',h⟩
    obtain ⟨k',hk',_⟩ := hmax e' he'
    exact le_antisymm (by rw [hd]; exact (hem he').trans_eq (hk'.trans (h k'))) hp

/-- For closed nonempty fibre spectra, the zero-defect criterion is literal
common spectral membership for one energy in the window. -/
theorem infDist_spectralDefect_zero_iff {P : Type*} [TopologicalSpace P]
    [CompactSpace P] [Nonempty P] (σ : P → Set ℝ) {H : ℝ} (hH : 0 ≤ H)
    (hne : ∀ k, (σ k).Nonempty) (hclosed : ∀ k, IsClosed (σ k))
    (hphase : ∀ e ∈ Set.Icc 0 H, Continuous (fun k => Metric.infDist e (σ k)))
    (henergy : ContinuousOn (phaseMaximum (fun (_ : Unit) e k => Metric.infDist e (σ k)) ())
      (Set.Icc 0 H)) :
    spectralDefect (fun (_ : Unit) e k => Metric.infDist e (σ k)) H () = 0 ↔
      ∃ e ∈ Set.Icc 0 H, ∀ k, e ∈ σ k := by
  have h := (spectralDefect_nonneg_and_zero_iff
    (fun (_ : Unit) e k => Metric.infDist e (σ k)) () hH hphase henergy
    (fun _ _ _ => Metric.infDist_nonneg)).2
  rw [h]
  constructor
  · rintro ⟨e,he,hzero⟩
    exact ⟨e,he,fun k => ((hclosed k).mem_iff_infDist_zero (hne k)).mpr (hzero k)⟩
  · rintro ⟨e,he,hm⟩
    exact ⟨e,he,fun k => Metric.infDist_zero_of_mem (hm k)⟩

/-- Compactness promotes pointwise nonzero defect to a common positive
clearance. The spectral application supplies continuity through min–max. -/
theorem positive_clearance_of_empty_zeroSet {A : Type*} [TopologicalSpace A]
    {K : Set A} (hK : IsCompact K) (hKne : K.Nonempty) (d : A → ℝ)
    (hc : ContinuousOn d K) (hpos : ∀ a ∈ K, 0 ≤ d a)
    (hzero : ¬∃ a ∈ K, d a = 0) : ∃ c > 0, ∀ a ∈ K, c ≤ d a := by
  obtain ⟨a,ha,hm⟩ := hK.exists_isMinOn hKne hc
  exact ⟨d a, lt_of_le_of_ne (hpos a ha) (fun h => hzero ⟨a,ha,h.symm⟩), fun b hb => hm hb⟩

/-- The named external Łojasiewicz and tube estimates imply the stated
volume power bound, with the zero-set distance represented by `ρ`. -/
theorem defect_sublevel_volume_power {A : Type*} [MeasurableSpace A]
    (μ : Measure A) (K : Set A) (d ρ : A → ℝ) (hρ : ∀ a ∈ K, 0 ≤ ρ a)
    {c p C : ℝ} (hc : 0 < c) (hp : 0 < p)
    (lojasiewicz_bound : ∀ a ∈ K, c * (ρ a)^p ≤ d a)
    (tube_volume_bound : ∀ r > 0, μ {a ∈ K | ρ a ≤ r} ≤ ENNReal.ofReal (C*r))
    {u : ℝ} (hu : 0 < u) :
    μ {a ∈ K | d a ≤ u} ≤ ENNReal.ofReal ((C/c^(1/p)) * u^(1/p)) := by
  let r := (u/c)^(1/p)
  have hr : 0 < r := Real.rpow_pos_of_pos (div_pos hu hc) _
  have hsubset : {a ∈ K | d a ≤ u} ⊆ {a ∈ K | ρ a ≤ r} := by
    rintro a ⟨ha,hd⟩
    refine ⟨ha,?_⟩
    have hle : (ρ a)^p ≤ u/c := (le_div_iff₀ hc).mpr (by
      rw [mul_comm]; exact (lojasiewicz_bound a ha).trans hd)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (hρ a ha) p)
      hle (one_div_nonneg.mpr hp.le)
    rw [← Real.rpow_mul (hρ a ha), one_div, mul_inv_cancel₀ hp.ne', Real.rpow_one] at hpow
    simpa only [r,one_div] using hpow
  have heq : C*r = (C/c^(1/p))*u^(1/p) := by
    rw [show r = (u/c)^(1/p) by rfl, Real.div_rpow hu.le hc.le]
    ring
  exact (measure_mono hsubset).trans ((tube_volume_bound r hr).trans_eq (congrArg ENNReal.ofReal heq))

/-- A local linear tube estimate extends to every positive radius after
increasing its constant by the finite mass of the coefficient box. -/
theorem extend_local_tube_volume_bound {A : Type*} [MeasurableSpace A]
    (μ : Measure A) (K : Set A) (ρ : A → ℝ) (hK : μ K ≠ ⊤) {C : ℝ}
    (local_tube_volume_bound : ∀ r, 0 < r → r ≤ 1 →
      μ {a ∈ K | ρ a ≤ r} ≤ ENNReal.ofReal (C*r)) :
    ∀ r > 0, μ {a ∈ K | ρ a ≤ r} ≤ ENNReal.ofReal (max C (μ K).toReal * r) := by
  intro r hr
  by_cases hle : r ≤ 1
  · exact (local_tube_volume_bound r hr hle).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le))
  · calc
      _ ≤ μ K := measure_mono fun _ h => h.1
      _ = ENNReal.ofReal (μ K).toReal := (ENNReal.ofReal_toReal hK).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans
        (le_mul_of_one_le_right (ENNReal.toReal_nonneg.trans (le_max_right _ _)) (le_of_not_ge hle)))


end PeriodicAcoustic.Remark136
