import PeriodicAcoustic.Class41CircleFourierTrace

/-! Pull back the physical circle L² space to one marked real cell.
Testing on a particular subinterval is a bounded linear functional. -/

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace ENNReal Interval

namespace PeriodicAcoustic.Class41

local instance circleOnePosPullback : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

abbrev CircleCellMeasure := (volume : Measure ℝ).restrict (Ioc 0 1)

private theorem unitCircleHaar_pullback :
    MeasurePreserving (fun t : ℝ => (t : AddCircle (1 : ℝ)))
      CircleCellMeasure (@AddCircle.haarAddCircle 1 circleOnePosPullback) := by
  simpa only [CircleCellMeasure,zero_add,AddCircle.volume_eq_smul_haarAddCircle,
    ENNReal.ofReal_one,one_smul] using AddCircle.measurePreserving_mk (1 : ℝ) 0

/-- Pullback to the marked interval as a linear isometry. -/
def circleFourier_pullback : CircleFourierL2 →ₗᵢ[ℂ] Lp ℂ 2 CircleCellMeasure :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun t : ℝ => (t : AddCircle (1 : ℝ))) unitCircleHaar_pullback

theorem circleFourier_pullback_ae (u : CircleFourierL2) :
    ∀ᵐ t ∂CircleCellMeasure, circleFourier_pullback u t = u (t : AddCircle (1 : ℝ)) :=
  Lp.coeFn_compMeasurePreserving u unitCircleHaar_pullback

/-- The pullback is square integrable on each subinterval of the marked
cell. This applies directly to the shifted-derivative vector. -/
theorem circleFourier_restrict_memLp (u : CircleFourierL2) {a c : ℝ}
    (ha : 0 ≤ a) (hc : c ≤ 1) :
    MemLp (fun t : ℝ => u (t : AddCircle (1 : ℝ))) 2 (volume.restrict (Ioc a c)) := by
  have hsub : Ioc a c ⊆ Ioc (0 : ℝ) 1 := Ioc_subset_Ioc ha hc
  have hmem := (memLp_congr_ae (circleFourier_pullback_ae u)).mp (Lp.memLp (circleFourier_pullback u))
  exact MemLp.mono_measure (Measure.restrict_mono hsub le_rfl) hmem

private theorem segmentGaugeTest_memLp (a c : ℝ) (w : ℝ → ℂ)
    (hw : Continuous w) {M : ℝ} (hM : ∀ x, ‖w x‖ ≤ M) :
    MemLp ((Ioc a c).indicator (fun x => conj (w x))) 2 CircleCellMeasure := by
  apply MemLp.of_bound ((Complex.continuous_conj.comp hw).aestronglyMeasurable.indicator measurableSet_Ioc) M
  apply Filter.Eventually.of_forall
  intro t
  by_cases ht : t ∈ Ioc a c
  · rw [indicator_of_mem ht,Function.comp_apply,Complex.norm_conj]
    exact hM t
  · rw [indicator_of_notMem ht,norm_zero]
    exact (norm_nonneg _).trans (hM t)

/-- Integration of a circle vector against a continuous bounded multiplier
on a subinterval is a bounded linear functional on the physical L² space. -/
def circleFourier_segmentIntegralCLM (a c : ℝ) (w : ℝ → ℂ)
    (hw : Continuous w) {M : ℝ} (hM : ∀ x, ‖w x‖ ≤ M) : CircleFourierL2 →L[ℂ] ℂ :=
  (innerSL ℂ ((segmentGaugeTest_memLp a c w hw hM).toLp _)).comp
    circleFourier_pullback.toContinuousLinearMap

theorem circleFourier_segmentIntegralCLM_apply (a c : ℝ) (w : ℝ → ℂ)
    (hw : Continuous w) {M : ℝ} (hM : ∀ x, ‖w x‖ ≤ M)
    (ha : 0 ≤ a) (hc : c ≤ 1) (hac : a ≤ c) (u : CircleFourierL2) :
    circleFourier_segmentIntegralCLM a c w hw hM u =
      ∫ t in a..c, w t * u (t : AddCircle (1 : ℝ)) := by
  let v := (segmentGaugeTest_memLp a c w hw hM).toLp _
  have hv := MemLp.coeFn_toLp (segmentGaugeTest_memLp a c w hw hM)
  have hsub : Ioc a c ⊆ Ioc (0 : ℝ) 1 := Ioc_subset_Ioc ha hc
  have hEq : ∀ᵐ t ∂CircleCellMeasure, inner ℂ (v t) (circleFourier_pullback u t) =
      (Ioc a c).indicator (fun t : ℝ => w t * u (t : AddCircle (1 : ℝ))) t := by
    filter_upwards [hv,circleFourier_pullback_ae u] with t ht hu
    rw [show v t = _ from ht,hu,RCLike.inner_apply']
    by_cases h : t ∈ Ioc a c
    · simp only [indicator_of_mem h,Complex.conj_conj]
    · simp only [indicator_of_notMem h,map_zero,zero_mul]
  change inner ℂ v (circleFourier_pullback u) = _
  rw [L2.inner_def,integral_congr_ae hEq,integral_indicator measurableSet_Ioc,
    intervalIntegral.integral_of_le hac,Measure.restrict_restrict_of_subset hsub]

theorem circleFourier_segmentIntegralCLM_apply_continuous (a c : ℝ) (w : ℝ → ℂ)
    (hw : Continuous w) {M : ℝ} (hM : ∀ x, ‖w x‖ ≤ M)
    (ha : 0 ≤ a) (hc : c ≤ 1) (hac : a ≤ c) (u : C(AddCircle (1 : ℝ),ℂ)) :
    circleFourier_segmentIntegralCLM a c w hw hM (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ u) =
      ∫ t in a..c, w t * u (t : AddCircle (1 : ℝ)) := by
  rw [circleFourier_segmentIntegralCLM_apply a c w hw hM ha hc hac]
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le hac]
  have h := unitCircleHaar_pullback.quasiMeasurePreserving.ae (ContinuousMap.coeFn_toLp (p := 2)
    (μ := AddCircle.haarAddCircle) (𝕜 := ℂ) u)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc ha hc) h] with t ht
  exact congrArg (w t * ·) ht

end PeriodicAcoustic.Class41
