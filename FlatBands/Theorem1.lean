import FlatBands.AxialSlope
import FlatBands.Comparison

open Filter Set
open scoped Topology

namespace FlatBands

/-- Distinct allowed limits at positive infinity separate every branch pair. -/
theorem branches_distinct_of_disjoint_slopes {I : Set ℝ} {f g : ℝ → ℝ}
    {S T : Set ℝ} (hI : ∀ s > 0, s ∈ I) (hST : Disjoint S T)
    (hf : ∃ a ∈ S, Tendsto (fun s => f s / s) atTop (𝓝 a))
    (hg : ∃ b ∈ T, Tendsto (fun s => g s / s) atTop (𝓝 b)) :
    ∃ s ∈ I, f s ≠ g s := by
  obtain ⟨a, ha, hfa⟩ := hf
  obtain ⟨b, hb, hgb⟩ := hg
  by_contra! heq
  have hevent : (fun s => f s / s) =ᶠ[atTop] (fun s => g s / s) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    rw [heq s (hI s hs)]
  have hab : a = b := tendsto_nhds_unique (hfa.congr' hevent) hgb
  exact Set.disjoint_left.mp hST ha (hab.symm ▸ hb)

/-- A fixed energy shift has no effect on the large-parameter slope. -/
theorem slope_of_shifted_branch {f : ℝ → ℝ} {M a : ℝ}
    (h : Tendsto (fun s => (f s + M) / s) atTop (𝓝 a)) :
    Tendsto (fun s => f s / s) atTop (𝓝 a) := by
  have hM : Tendsto (fun s : ℝ => M / s) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero : Tendsto (fun s : ℝ => s⁻¹) atTop (𝓝 0)).const_mul M
  simpa only [sub_zero, ← sub_div, add_sub_cancel_right] using h.sub hM

/-- The one-entry comparison conclusion under the analytic labeling and
axial slope hypotheses for the two fibres. -/
theorem oneEntry_finite_of_analyticBranches {I J W : Set ℝ} {left right : ℝ → Set ℝ}
    (F : BranchFamily I left) (G : BranchFamily I right)
    (hI : IsPreconnected I) (hpos : ∀ s > 0, s ∈ I)
    (hF : ∀ j, ∃ a ∈ axialSpectrum 0,
      Tendsto (fun s => F.branch j s / s) atTop (𝓝 a))
    (hG : ∀ j, ∃ a ∈ axialSpectrum Real.pi,
      Tendsto (fun s => G.branch j s / s) atTop (𝓝 a))
    (hJ : IsCompact J) (hJI : J ⊆ I) (hW : BddAbove W) :
    (comparisonSet I left right ∩ (J ×ˢ W)).Finite :=
  finite_comparison_on_rectangle F G hI hJ hJI hW fun i j =>
    branches_distinct_of_disjoint_slopes hpos axialSpectrum_zero_disjoint_pi (hF i) (hG j)

/-- Joint local finiteness and countability of its parameter projection. -/
theorem oneEntry_localFinite_countable_of_analyticBranches {I : Set ℝ}
    {left right : ℝ → Set ℝ} (F : BranchFamily I left) (G : BranchFamily I right)
    (hopen : IsOpen I) (hI : IsPreconnected I) (hpos : ∀ s > 0, s ∈ I)
    (hF : ∀ j, ∃ a ∈ axialSpectrum 0,
      Tendsto (fun s => F.branch j s / s) atTop (𝓝 a))
    (hG : ∀ j, ∃ a ∈ axialSpectrum Real.pi,
      Tendsto (fun s => G.branch j s / s) atTop (𝓝 a)) :
    (∀ p : ℝ × ℝ, p.1 ∈ I → ∃ U ∈ 𝓝 p, (comparisonSet I left right ∩ U).Finite) ∧
      (Prod.fst '' comparisonSet I left right).Countable := by
  refine ⟨locally_finite_of_finite_rectangles hopen
    (fun {_ _} hJ hJI hW =>
      oneEntry_finite_of_analyticBranches F G hI hpos hF hG hJ hJI hW.bddAbove), ?_⟩
  exact countable_comparison_projection F G hopen hI fun i j =>
    branches_distinct_of_disjoint_slopes hpos axialSpectrum_zero_disjoint_pi (hF i) (hG j)

/-- A single parameter with disjoint fibre spectra suffices for joint local
finiteness once the two global analytic families have been constructed.
This is the comparison step for the identity perturbation. -/
theorem finite_comparison_of_disjoint_at {I J W : Set ℝ} {left right : ℝ → Set ℝ}
    (F : BranchFamily I left) (G : BranchFamily I right)
    (hI : IsPreconnected I) {s₀ : ℝ} (hs₀ : s₀ ∈ I)
    (hdisj : Disjoint (left s₀) (right s₀))
    (hFl : ∀ j, F.branch j s₀ ∈ left s₀)
    (hGr : ∀ j, G.branch j s₀ ∈ right s₀)
    (hJ : IsCompact J) (hJI : J ⊆ I) (hW : BddAbove W) :
    (comparisonSet I left right ∩ (J ×ˢ W)).Finite := by
  apply finite_comparison_on_rectangle F G hI hJ hJI hW
  intro i j
  refine ⟨s₀, hs₀, ?_⟩
  intro heq
  exact Set.disjoint_left.mp hdisj (hFl i) (heq.symm ▸ hGr j)

end FlatBands
