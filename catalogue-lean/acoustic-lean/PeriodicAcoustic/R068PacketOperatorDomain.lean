import PeriodicAcoustic.R068PacketChartMeasure
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.LinearPMap

/-! Chart packets of norm one are genuine global smooth test vectors and
belong to the common operator domains of closed differential extensions. -/

noncomputable section

open MeasureTheory Set
open scoped Topology NNReal ENNReal Manifold ContDiff

namespace PeriodicAcoustic.Remark068

theorem norm_sq_toLp_of_integral_sq {M : Type*} [MeasurableSpace M]
    (μ : Measure M) (u : M → ℂ) (hu : MemLp u 2 μ) :
    ‖hu.toLp u‖^2 = ∫ x, ‖u x‖^2 ∂μ := by
  let f := hu.toLp u
  change ‖f‖^2 = ∫ x, ‖u x‖^2 ∂μ
  have hSelf : inner ℂ f f = ((‖f‖ : ℝ) : ℂ)^2 :=
    inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f
  have hI : (∫ x, inner ℂ (f x) (f x) ∂μ) = ((∫ x, ‖u x‖^2 ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (hu.coeFn_toLp.mono fun x hx => ?_)
    have he : inner ℂ (f x) (f x) = ((‖f x‖ : ℝ) : ℂ)^2 :=
      inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (f x)
    change inner ℂ (f x) (f x) = ((‖u x‖^2 : ℝ) : ℂ)
    change f x = u x at hx
    rw [he,hx,← Complex.ofReal_pow]
  calc
    ‖f‖^2 = (inner ℂ f f).re := by
      rw [hSelf,← Complex.ofReal_pow,Complex.ofReal_re]
    _ = ∫ x, ‖u x‖^2 ∂μ := by rw [L2.inner_def,hI,Complex.ofReal_re]

/-- A chart test function of coordinate norm one gives an actual smooth
global norm-one Hilbert vector in the physical positive density. -/
theorem chart_halfDensity_smooth_unit_L2
    {M : Type*} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace LocalPlane M] (e : OpenPartialHomeomorph M LocalPlane)
    (he : ContMDiffOn 𝓘(ℝ, LocalPlane) 𝓘(ℝ, LocalPlane) ∞ e e.source)
    (μ : Measure M) (ν : Measure LocalPlane) (ρ : LocalPlane → ℝ≥0)
    (hρ : ContDiff ℝ ∞ (fun x => (ρ x : ℝ))) (hρMeas : Measurable ρ)
    (hPos : ∀ x, 0 < (ρ x : ℝ))
    (hDensity :
      Measure.map e.toHomeomorphSourceTarget.toMeasurableEquiv (Measure.comap Subtype.val μ) =
        (Measure.comap Subtype.val ν : Measure e.target).withDensity
          (fun x : e.target => (ρ x : ℝ≥0∞)))
    (u : LocalPlane → ℂ) (hu : ContDiff ℝ ∞ u) {K : Set LocalPlane}
    (hK : IsCompact K) (hTarget : K ⊆ e.target) (hSupp : Function.support u ⊆ K)
    (hUnit : (∫ x, ‖u x‖^2 ∂ν) = 1) :
    let v := extendChartPacket e (inverseHalfDensity ρ u)
    ContMDiff 𝓘(ℝ, LocalPlane) 𝓘(ℝ, ℂ) ∞ v ∧ ∃ hv : MemLp v 2 μ, ‖hv.toLp v‖ = 1 := by
  intro v
  have hF : ContDiff ℝ ∞ (inverseHalfDensity ρ u) := by
    unfold inverseHalfDensity
    apply ((hρ.sqrt (fun x => (hPos x).ne')).inv
      (fun x => (Real.sqrt_pos.mpr (hPos x)).ne')).smul hu
  have hK' : Function.support (inverseHalfDensity ρ u) ⊆ K := by
    intro x hx
    apply hSupp
    by_contra h
    exact hx (by simp [inverseHalfDensity,Function.notMem_support.mp h])
  have hSmooth := extendChartPacket_contMDiff e he (inverseHalfDensity ρ u) hF hK hTarget hK'
  refine ⟨hSmooth,?_⟩
  have hInt : (∫ x, ‖v x‖^2 ∂μ) = 1 :=
    (integral_sq_norm_chart_halfDensity e μ ν ρ hρMeas (fun x _ => hPos x)
      hDensity u (hSupp.trans hTarget)).trans hUnit
  have hv : MemLp v 2 μ := (memLp_two_iff_integrable_sq_norm
    hSmooth.continuous.aestronglyMeasurable).2 (Integrable.of_integral_ne_zero (by rw [hInt]; exact one_ne_zero))
  refine ⟨hv,?_⟩
  have hn := (norm_sq_toLp_of_integral_sq μ v hv).trans hInt
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hn)

structure SmoothChartL2Test (M : Type*) [TopologicalSpace M] [ChartedSpace LocalPlane M]
    [MeasurableSpace M] (μ : Measure M) where
  value : M → ℂ
  smooth : ContMDiff 𝓘(ℝ, LocalPlane) 𝓘(ℝ, ℂ) ∞ value
  memLp : MemLp value 2 μ

def SmoothChartL2Test.toLp {M : Type*} [TopologicalSpace M] [ChartedSpace LocalPlane M]
    [MeasurableSpace M] {μ : Measure M} (u : SmoothChartL2Test M μ) : Lp ℂ 2 μ :=
  u.memLp.toLp u.value

/-- The actual normalized smooth global packet lies in the domain of
each closed extension of its indicated differential expression. -/
theorem chart_halfDensity_unit_test_in_closed_domains
    {M J : Type*} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace LocalPlane M] (e : OpenPartialHomeomorph M LocalPlane)
    (he : ContMDiffOn 𝓘(ℝ, LocalPlane) 𝓘(ℝ, LocalPlane) ∞ e e.source)
    (μ : Measure M) (ν : Measure LocalPlane) (ρ : LocalPlane → ℝ≥0)
    (hρ : ContDiff ℝ ∞ (fun x => (ρ x : ℝ))) (hρMeas : Measurable ρ)
    (hPos : ∀ x, 0 < (ρ x : ℝ))
    (hDensity :
      Measure.map e.toHomeomorphSourceTarget.toMeasurableEquiv (Measure.comap Subtype.val μ) =
        (Measure.comap Subtype.val ν : Measure e.target).withDensity
          (fun x : e.target => (ρ x : ℝ≥0∞)))
    (u : LocalPlane → ℂ) (hu : ContDiff ℝ ∞ u) {K : Set LocalPlane}
    (hK : IsCompact K) (hTarget : K ⊆ e.target) (hSupp : Function.support u ⊆ K)
    (hUnit : (∫ x, ‖u x‖^2 ∂ν) = 1)
    (P : J → (Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ)) (Q : J → SmoothChartL2Test M μ → Lp ℂ 2 μ)
    (hExtension : ∀ j, closure (range fun v : SmoothChartL2Test M μ => (v.toLp,Q j v)) ⊆ (P j).graph) :
    ∃ v : SmoothChartL2Test M μ,
      v.value = extendChartPacket e (inverseHalfDensity ρ u) ∧ ‖v.toLp‖ = 1 ∧
        ∀ j, (v.toLp,Q j v) ∈ (P j).graph := by
  obtain ⟨hSmooth,hLp,hNorm⟩ := chart_halfDensity_smooth_unit_L2 e he μ ν ρ hρ hρMeas
    hPos hDensity u hu hK hTarget hSupp hUnit
  let v : SmoothChartL2Test M μ := ⟨extendChartPacket e (inverseHalfDensity ρ u),hSmooth,hLp⟩
  exact ⟨v,rfl,hNorm,fun j => hExtension j (subset_closure ⟨v,rfl⟩)⟩

end PeriodicAcoustic.Remark068
