import PeriodicAcoustic.RealSublevelEstimate
import Mathlib.MeasureTheory.Measure.Prod

/-! A derivative lower bound at a divisor tangency gives a linear
tilt-area exclusion by integrating over the transverse direction. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace PeriodicAcoustic.Class20

/-- A uniform straight-line derivative gap bounds each small
tangency-value section by a constant times its threshold. -/
theorem tilt_sublevel_measure_le_of_lineDerivative
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (U : Set Y) (hU : MeasurableSet U)
    (D : Set (Y × ℝ)) (hD : MeasurableSet D) (F : Y × ℝ → ℝ) (hF : Measurable F)
    (lo hi : Y → ℝ)
    (hFiber : ∀ z ∈ D, z.1 ∈ U ∧ z.2 ∈ Ioo (lo z.1) (hi z.1))
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (hDiff : ∀ y ∈ U, DifferentiableOn ℝ (fun t => F (y,t)) (Ioo (lo y) (hi y)))
    (hLower : ∀ y ∈ U, ∀ t ∈ Ioo (lo y) (hi y), c ≤ |deriv (fun s => F (y,s)) t|) :
    (μ.prod volume) {z ∈ D | |F z| < ε} ≤ μ U * ENNReal.ofReal (8*ε/c) := by
  let W : Set (Y × ℝ) := {z ∈ D | |F z| < ε}
  let C := ENNReal.ofReal (8*ε/c)
  have hW : MeasurableSet W := hD.inter (measurableSet_lt (continuous_abs.measurable.comp hF) measurable_const)
  have hSection (y : Y) : (volume : Measure ℝ) (Prod.mk y ⁻¹' W) ≤ U.indicator (fun _ => C) y := by
    by_cases hy : y ∈ U
    · rw [Set.indicator_of_mem hy]
      have hSmall : Prod.mk y ⁻¹' W ⊆ {t ∈ Ioo (lo y) (hi y) | |F (y,t)| ≤ ε} :=
        fun t ht => ⟨(hFiber (y,t) ht.1).2,ht.2.le⟩
      apply (measure_mono hSmall).trans
      have hCont (k : ℕ) (hk : k < 1) : ContinuousOn (iteratedDeriv k (fun t => F (y,t))) (Ioo (lo y) (hi y)) := by
        have he : k = 0 := Nat.lt_one_iff.mp hk
        simpa only [he,iteratedDeriv_zero] using (hDiff y hy).continuousOn
      have hD' (k : ℕ) (hk : k < 1) :
          DifferentiableOn ℝ (iteratedDeriv k (fun t => F (y,t))) (Ioo (lo y) (hi y)) := by
        have he : k = 0 := Nat.lt_one_iff.mp hk
        simpa only [he,iteratedDeriv_zero] using hDiff y hy
      have hL (t : ℝ) (ht : t ∈ Ioo (lo y) (hi y)) :
          c ≤ |iteratedDeriv 1 (fun s => F (y,s)) t| := by
        simpa only [iteratedDeriv_one] using hLower y hy t ht
      have he := volume_sublevel_le_of_iteratedDeriv_lower_bound (m := 1) (by decide)
        (fun t => F (y,t)) hc hε hCont hD' hL
      norm_num [Real.rpow_one] at he
      have hConst : (4 : ℝ)*(2*ε/c) = 8*ε/c := by ring
      change _ ≤ ENNReal.ofReal (8*ε/c)
      rw [← hConst,ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ)),ENNReal.ofReal_ofNat]
      exact he
    · rw [Set.indicator_of_notMem hy]
      have hEmpty : Prod.mk y ⁻¹' W = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro t ht
        exact hy (hFiber (y,t) ht.1).1
      rw [hEmpty,measure_empty]
  calc
    _ = ∫⁻ y, (volume : Measure ℝ) (Prod.mk y ⁻¹' W) ∂μ := Measure.prod_apply hW
    _ ≤ ∫⁻ y, U.indicator (fun _ => C) y ∂μ := lintegral_mono hSection
    _ = _ := by rw [lintegral_indicator_const hU,mul_comm]

/-- A countable collection of tilt exclusions leaves a simultaneous
admissible tilt when their summed area is smaller than the disk. -/
theorem exists_tilt_outside_countable_exclusions {X ι : Type*} [MeasurableSpace X] [Countable ι]
    (μ : Measure X) (D : Set X) (excluded : ι → Set X) (B : ι → ℝ≥0∞)
    (hB : ∀ i, μ (excluded i) ≤ B i) (hSum : (∑' i, B i) < μ D) :
    ∃ x ∈ D, ∀ i, x ∉ excluded i := by
  have hμ : μ (⋃ i, excluded i) ≤ ∑' i, B i :=
    (measure_iUnion_le excluded).trans (ENNReal.tsum_le_tsum hB)
  have hNot : ¬ D ⊆ ⋃ i, excluded i := fun h => hSum.not_ge ((measure_mono h).trans hμ)
  obtain ⟨x,hx,hExcluded⟩ := not_subset.mp hNot
  exact ⟨x,hx,fun i hi => hExcluded (Set.mem_iUnion.mpr ⟨i,hi⟩)⟩

end PeriodicAcoustic.Class20
