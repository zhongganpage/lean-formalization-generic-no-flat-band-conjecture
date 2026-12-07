import FlatBands.Rellich
import FlatBands.SpectralCluster

open Filter Set
open scoped InnerProductSpace Topology

namespace FlatBands

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem norm_eq_of_inner_map {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {U : K →L[ℂ] H} (hU : ∀ x y, inner ℂ (U x) (U y) = inner ℂ x y) (x : K) :
    ‖U x‖ = ‖x‖ := by
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) (U x)).symm.trans
    ((congrArg (RCLike.re : ℂ → ℝ) (hU x x)).trans (inner_self_eq_norm_sq (𝕜 := ℂ) x))

/-- Compress an analytic operator family to the range of an analytic projection. -/
theorem exists_analyticCompression_of_projection
    {A P : ℝ → H →L[ℂ] H} {a : ℝ} (hA : AnalyticAt ℝ A a) (hP : AnalyticAt ℝ P a)
    (hproj : ∀ᶠ t in 𝓝 a, IsIdempotentElem (P t) ∧ Commute (P t) (A t))
    [FiniteDimensional ℂ (P a).range] :
    ∃ (J : ℝ → (P a).range →L[ℂ] H) (B : ℝ → (P a).range →L[ℂ] (P a).range),
      AnalyticAt ℝ B a ∧ IsAnalyticCompression A B J a ∧
      ∀ᶠ t in 𝓝 a, (J t).range = (P t).range ∧ (IsSelfAdjoint (A t) → IsSelfAdjoint (B t)) := by
  obtain ⟨J, B, hJ, hB, hmem⟩ := analytic_compression_onto_projection_range hP hA
    (hproj.mono fun _ h x => congrArg (fun T : H →L[ℂ] H => T x) h.1)
    (hproj.mono fun _ h x => congrArg (fun T : H →L[ℂ] H => T x) h.2.eq.symm)
  refine ⟨J, B, hB, ⟨hJ, ?_⟩, hmem.mono fun _ ht => ⟨ht.2.1, ht.2.2.2⟩⟩
  exact hmem.mono (fun _ ht x => ⟨norm_eq_of_inner_map ht.1 x, (ht.2.2.1 x).symm⟩)

/-- An analytic proper splitting reduces a finite-dimensional Rellich problem
to two lower-dimensional ones. -/
theorem hasRellichGerm_of_proper_projection [FiniteDimensional ℂ H]
    {A P : ℝ → H →L[ℂ] H} {a : ℝ} (hA : AnalyticAt ℝ A a) (hP : AnalyticAt ℝ P a)
    (hS : ∀ᶠ t in 𝓝 a, IsSelfAdjoint (A t))
    (hproj : ∀ᶠ t in 𝓝 a, IsIdempotentElem (P t) ∧ Commute (P t) (A t))
    (hsmall : Module.finrank ℂ (P a).range < Module.finrank ℂ H)
    (hsmall' : Module.finrank ℂ (1 - P a).range < Module.finrank ℂ H)
    (ih : ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      [FiniteDimensional ℂ K], ∀ (B : ℝ → K →L[ℂ] K), Module.finrank ℂ K < Module.finrank ℂ H →
        AnalyticAt ℝ B a → (∀ᶠ t in 𝓝 a, IsSelfAdjoint (B t)) → HasRellichGerm B a) :
    HasRellichGerm A a := by
  let Q : ℝ → H →L[ℂ] H := fun t => 1 - P t
  have hQ : AnalyticAt ℝ Q a := analyticAt_const.sub hP
  have hQproj : ∀ᶠ t in 𝓝 a, IsIdempotentElem (Q t) ∧ Commute (Q t) (A t) :=
    hproj.mono fun _ ht => ⟨ht.1.one_sub, (Commute.one_left _).sub_left ht.2⟩
  obtain ⟨J, B, hB, hJ, hJP⟩ := exists_analyticCompression_of_projection hA hP hproj
  obtain ⟨K, C, hC, hK, hKQ⟩ := exists_analyticCompression_of_projection hA hQ hQproj
  have hBsa : ∀ᶠ t in 𝓝 a, IsSelfAdjoint (B t) := by
    filter_upwards [hJP, hS] with t ht htsa
    exact ht.2 htsa
  have hCsa : ∀ᶠ t in 𝓝 a, IsSelfAdjoint (C t) := by
    filter_upwards [hKQ, hS] with t ht htsa
    exact ht.2 htsa
  apply HasRellichGerm.of_two_compressions (ih (P a).range B hsmall hB hBsa)
    (ih (Q a).range C hsmall' hC hCsa) hJ hK
  filter_upwards [hproj, hJ.2, hK.2, hJP, hKQ] with t ht hJt hKt hJPt hKQt E hE
  rcases eigenvalues_in_one_of_complementary_ranges ht.2 hE with ⟨v, hmem, hv, he⟩ | ⟨v, hmem, hv, he⟩
  · exact Or.inl (isRealEigenvalue_of_mem_compression_range hJt hv he (hJPt.1.symm ▸ hmem))
  · exact Or.inr (isRealEigenvalue_of_mem_compression_range hKt hv he (hKQt.1.symm ▸ hmem))

end FlatBands
