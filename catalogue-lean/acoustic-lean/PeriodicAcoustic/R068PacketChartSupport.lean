import PeriodicAcoustic.R068CanonicalPoisson
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported

/-! Extension by zero of a packet with compact support inside a smooth
coordinate chart is smooth on the entire manifold. -/

noncomputable section

open Filter Set
open scoped Topology Manifold ContDiff

namespace PeriodicAcoustic.Remark068

def extendChartPacket {M : Type*} [TopologicalSpace M]
    (e : OpenPartialHomeomorph M LocalPlane) (f : LocalPlane → ℂ) : M → ℂ :=
  e.source.indicator (fun x => f (e x))

theorem extendChartPacket_tsupport_subset {M : Type*} [TopologicalSpace M] [T2Space M]
    (e : OpenPartialHomeomorph M LocalPlane) (f : LocalPlane → ℂ)
    {K : Set LocalPlane} (hK : IsCompact K) (hTarget : K ⊆ e.target)
    (hSupp : Function.support f ⊆ K) :
    tsupport (extendChartPacket e f) ⊆ e.source := by
  have hImage : IsCompact (e.symm '' K) :=
    hK.image_of_continuousOn (e.continuousOn_symm.mono hTarget)
  have hClosed : IsClosed (e.symm '' K) := hImage.isClosed
  have hSupp' : Function.support (extendChartPacket e f) ⊆ e.symm '' K := by
    intro x hx
    have hs : x ∈ e.source := by
      by_contra h
      apply hx
      simp [extendChartPacket,h]
    have hf : f (e x) ≠ 0 := by simpa [extendChartPacket,hs] using hx
    exact ⟨e x,hSupp hf,e.left_inv hs⟩
  have hClose : tsupport (extendChartPacket e f) ⊆ e.symm '' K :=
    closure_minimal hSupp' hClosed
  apply hClose.trans
  rintro _ ⟨y,hy,rfl⟩
  exact e.map_target (hTarget hy)

/-- A function smooth on an open neighborhood of its topological support
is smooth everywhere. -/
theorem contMDiff_of_tsupport_subset_open
    {M : Type*} [TopologicalSpace M] [ChartedSpace LocalPlane M]
    (u : M → ℂ) {s : Set M} (hs : IsOpen s)
    (hSmooth : ContMDiffOn 𝓘(ℝ, LocalPlane) 𝓘(ℝ, ℂ) ∞ u s)
    (hSupport : tsupport u ⊆ s) :
    ContMDiff 𝓘(ℝ, LocalPlane) 𝓘(ℝ, ℂ) ∞ u := by
  intro x
  by_cases h : x ∈ s
  · exact (hSmooth x h).contMDiffAt (hs.mem_nhds h)
  · have h' : x ∉ tsupport u := fun hx => h (hSupport hx)
    have heq : u =ᶠ[𝓝 x] fun _ => 0 := by
      have hN := (isClosed_tsupport u).isOpen_compl.mem_nhds h'
      exact Filter.Eventually.mono hN fun y hy => image_eq_zero_of_notMem_tsupport hy
    exact contMDiffAt_const.congr_of_eventuallyEq heq

theorem extendChartPacket_contMDiff {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace LocalPlane M] (e : OpenPartialHomeomorph M LocalPlane)
    (he : ContMDiffOn 𝓘(ℝ, LocalPlane) 𝓘(ℝ, LocalPlane) ∞ e e.source)
    (f : LocalPlane → ℂ) (hf : ContDiff ℝ ∞ f) {K : Set LocalPlane}
    (hK : IsCompact K) (hTarget : K ⊆ e.target) (hSupp : Function.support f ⊆ K) :
    ContMDiff 𝓘(ℝ, LocalPlane) 𝓘(ℝ, ℂ) ∞ (extendChartPacket e f) := by
  apply contMDiff_of_tsupport_subset_open _ e.open_source
    _ (extendChartPacket_tsupport_subset e f hK hTarget hSupp)
  have hF : ContMDiffOn 𝓘(ℝ, LocalPlane) 𝓘(ℝ, ℂ) ∞ f Set.univ :=
    hf.contMDiff.contMDiffOn
  apply (hF.comp he (fun _ _ => Set.mem_univ _)).congr
  intro x hx
  simp [extendChartPacket,hx]

end PeriodicAcoustic.Remark068
