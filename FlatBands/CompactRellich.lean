import FlatBands.RellichSpectrum
import FlatBands.TorusClusters

open Filter Set Metric TopologicalSpace
open scoped Topology

namespace FlatBands

universe u

/-- Finite-dimensional Rellich selection applied to a compact-resolvent
cluster gives local analytic normalized eigenpairs near any nonzero energy. -/
theorem hasLocalResolventClusters_of_finiteRellich
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
    (hfinite : ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      [FiniteDimensional ℂ E], ∀ (B : ℝ → E →L[ℂ] E) (a : ℝ),
      AnalyticAt ℝ B a → (∀ᶠ t in 𝓝 a, IsSelfAdjoint (B t)) → HasRellichGerm B a)
    {R : ℝ → H →L[ℂ] H} {I : Set ℝ} (hI : IsOpen I)
    (hR : AnalyticOnNhd ℝ R I) (hK : ∀ s ∈ I, IsCompactOperator (R s))
    (hS : ∀ s ∈ I, IsSelfAdjoint (R s)) : HasLocalResolventClusters R I := by
  classical
  intro a ha μ hμ _
  have ha' : ∀ᶠ t in 𝓝 a, t ∈ I := hI.mem_nhds ha
  have hKs : ∀ᶠ t in 𝓝 a, IsCompactOperator (R t) := ha'.mono fun t ht => hK t ht
  have hSs : ∀ᶠ t in 𝓝 a, IsSelfAdjoint (R t) := ha'.mono fun t ht => hS t ht
  let C := localSpectralCluster (hR a ha) hKs
    (hSs.mono fun _ h => ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp h)
    (Complex.ofReal_ne_zero.mpr hμ)
  let P := C.projection
  let _ : FiniteDimensional ℂ (P a).range := C.finiteDimensional_range
  have hproj : ∀ᶠ t in 𝓝 a, IsIdempotentElem (P t) ∧ Commute (P t) (R t) :=
    C.eventually_projection.mono fun _ ht => ⟨ht.1, ht.2.1⟩
  obtain ⟨J, B, hB, hJ, hJP⟩ := exists_analyticCompression_of_projection (hR a ha) C.analyticAt_projection hproj
  have hBS : ∀ᶠ t in 𝓝 a, IsSelfAdjoint (B t) := by
    filter_upwards [hJP, hSs] with t ht htsa
    exact ht.2 htsa
  obtain ⟨fs, hf, hcover⟩ := hfinite (P a).range B a hB hBS
  let δ := min C.radius (|μ| / 2)
  have hμpos : 0 < |μ| := abs_pos.mpr hμ
  have hδ : 0 < δ := lt_min C.radius_pos (by positivity)
  let gs := fs.filter fun f => decide (f a ≠ 0)
  have hmem (f : ℝ → ℝ) : f ∈ gs ↔ f ∈ fs ∧ f a ≠ 0 := by simp [gs]
  have hnear : ∀ᶠ t in 𝓝 a, ∀ f ∈ fs, |f t - f a| < |μ| / 2 := by
    suffices ∀ᶠ t in 𝓝 a, ∀ f ∈ fs.toFinset, |f t - f a| < |μ| / 2 by simpa using this
    apply (Filter.eventually_all_finset fs.toFinset).2
    intro f hfm
    have h := (hf f (List.mem_toFinset.mp hfm)).1.continuousAt.tendsto.eventually
      (Metric.ball_mem_nhds (f a) (show 0 < |μ| / 2 by positivity))
    simpa only [mem_ball, Real.dist_eq] using h
  refine ⟨δ, gs, hδ, ?_, ?_⟩
  · intro f hfm
    obtain ⟨hfm, hfa⟩ := (hmem f).mp hfm
    obtain ⟨hf', v, hv, he⟩ := hf f hfm
    exact ⟨hfa, hf', (fun t => J t (v t)), hJ.lift_eigenvector hv he⟩
  · filter_upwards [hcover, hJP, hJ.2, C.eventually_projection, hnear] with t ht hJPt hJt hPt hn e he hE
    obtain ⟨v, hv, hev⟩ := hE
    have hd : (e : ℂ) ∈ ball ((μ : ℝ) : ℂ) C.radius := by
      rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact he.trans_le (min_le_left _ _)
    have hPv : P t v = v := hPt.2.2.2.2 (e : ℂ) hd v hev
    have hJv : v ∈ (J t).range := hJPt.1.symm ▸ (show v ∈ (P t).range from ⟨v, hPv⟩)
    obtain ⟨f, hfm, hef⟩ := ht e (isRealEigenvalue_of_mem_compression_range hJt hv hev hJv)
    refine ⟨f, (hmem f).2 ⟨hfm, ?_⟩, hef⟩
    intro hfzero
    have hfsmall := hn f hfm
    rw [hfzero, sub_zero, ← hef] at hfsmall
    have htriangle := abs_sub_le μ e 0
    rw [sub_zero, sub_zero, abs_sub_comm μ e] at htriangle
    have hesmall := he.trans_le (min_le_right C.radius (|μ| / 2))
    linarith only [htriangle, hesmall, hfsmall]

end FlatBands
