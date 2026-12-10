import PeriodicAcoustic.RegularizedKernelProjection
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Measurable vectors in kernels of a family of bounded operators.
Only the source Hilbert space needs to be separable. -/

noncomputable section
open Filter MeasureTheory Set TopologicalSpace
open scoped Topology ENNReal
namespace PeriodicAcoustic

variable {X H J : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]

theorem kernelProjection_aestronglyMeasurable (μ : Measure X) (T : X → H →L[ℂ] J)
    (hT : AEStronglyMeasurable T μ) (v : H) :
    AEStronglyMeasurable (fun x => kernelProjection (T x) v) μ := by
  refine aestronglyMeasurable_of_tendsto_ae (f := fun n x => regularizedKernel (T x) n v) atTop
    (fun n => ?_) (Eventually.of_forall fun x => tendsto_regularizedKernel (T x) v)
  have hc : Continuous (fun L : H →L[ℂ] J => regularizedKernel L n v) :=
    (continuous_regularizedKernel n).clm_apply continuous_const
  exact hc.comp_aestronglyMeasurable hT

theorem kernelProjection_memLp (μ : Measure X) [IsFiniteMeasure μ] (T : X → H →L[ℂ] J)
    (hT : AEStronglyMeasurable T μ) (v : H) :
    MemLp (fun x => kernelProjection (T x) v) 2 μ :=
  (memLp_top_of_bound (kernelProjection_aestronglyMeasurable μ T hT v) ‖v‖
    (Eventually.of_forall fun x => norm_kernelProjection_apply_le (T x) v)).mono_exponent le_top

/-- Positive measure of nontrivial kernels yields a nonzero square-integrable
kernel section. A single fixed vector from a countable dense set suffices. -/
theorem exists_nonzero_Lp_kernel_section_of_total {ι : Type*} [Countable ι]
    (μ : Measure X) [IsFiniteMeasure μ] (T : X → H →L[ℂ] J) (hT : AEStronglyMeasurable T μ)
    (d : ι → H) (hd : (Submodule.span ℂ (range d)).topologicalClosure = ⊤)
    (hker : ∃ᵐ x ∂μ, ∃ u : H, u ≠ 0 ∧ T x u = 0) :
    ∃ f : Lp H 2 μ, f ≠ 0 ∧ ∀ᵐ x ∂μ, T x (f x) = 0 := by
  let f (n : ι) := (kernelProjection_memLp μ T hT (d n)).toLp _
  have hrep (n : ι) : (f n : X → H) =ᵐ[μ] fun x => kernelProjection (T x) (d n) :=
    (kernelProjection_memLp μ T hT (d n)).coeFn_toLp
  have hnon : ∃ n, f n ≠ 0 := by
    by_contra! hall
    have hzero (n : ι) : ∀ᵐ x ∂μ, kernelProjection (T x) (d n) = 0 := by
      have h := (hrep n).symm
      rw [hall n] at h
      exact h.trans (Lp.coeFn_zero H 2 μ)
    apply hker
    filter_upwards [ae_all_iff.mpr hzero] with x hx
    rintro ⟨u, hu, hTu⟩
    have he : Submodule.span ℂ (range d) ≤ (kernelProjection (T x)).ker :=
      Submodule.span_le.mpr (by rintro _ ⟨n,rfl⟩; exact hx n)
    have hclose := (Submodule.span ℂ (range d)).topologicalClosure_minimal he (kernelProjection (T x)).isClosed_ker
    rw [hd] at hclose
    exact hu ((kernelProjection_of_mem (T x) hTu).symm.trans (hclose (Submodule.mem_top (R := ℂ) (x := u))))
  obtain ⟨n,hn⟩ := hnon
  refine ⟨f n,hn,?_⟩
  filter_upwards [hrep n] with x hx
  rw [hx]
  exact kernelProjection_mem (T x) (d n)

theorem exists_nonzero_Lp_kernel_section (μ : Measure X) [IsFiniteMeasure μ] [SeparableSpace H]
    (T : X → H →L[ℂ] J) (hT : AEStronglyMeasurable T μ)
    (hker : ∃ᵐ x ∂μ, ∃ u : H, u ≠ 0 ∧ T x u = 0) :
    ∃ f : Lp H 2 μ, f ≠ 0 ∧ ∀ᵐ x ∂μ, T x (f x) = 0 := by
  apply exists_nonzero_Lp_kernel_section_of_total μ T hT (denseSeq H) _ hker
  apply top_unique
  intro x _
  exact closure_mono (Submodule.subset_span (R := ℂ) (s := range (denseSeq H))) (denseRange_denseSeq H x)

end PeriodicAcoustic
