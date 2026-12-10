import PeriodicAcoustic.Class197FlowBranchLimit
import PeriodicAcoustic.GenericAnchor

/-! Discrete branch coincidences from periodic and antiperiodic square slopes. -/

noncomputable section

open Set Filter
open scoped Topology

namespace PeriodicAcoustic.Class197

private theorem no_global_flow_branch_match {T : ℝ} (hT : T ≠ 0)
    {I : Set ℝ} (hlarge : Ioi (1:ℝ) ⊆ I) {f g : ℝ → ℝ} {L₀ L₁ : ℝ}
    (h₀ : L₀ ∈ Set.range (fun j : ℤ => flowFrequency T 0 j ^ 2))
    (h₁ : L₁ ∈ Set.range (fun j : ℤ => flowFrequency T Real.pi j ^ 2))
    (hf : Tendsto (fun r => r*(f r⁻¹+1)) (𝓝[>] 0) (𝓝 L₀))
    (hg : Tendsto (fun r => r*(g r⁻¹+1)) (𝓝[>] 0) (𝓝 L₁)) : ¬ EqOn f g I := by
  intro he
  apply flow_periodic_antiperiodic_limits_distinct hT h₀ h₁ hf hg
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with r hr
  have hr' : 1 < r⁻¹ := by rw [lt_inv_comm₀ zero_lt_one hr.1,inv_one]; exact hr.2
  rw [he (hlarge hr')]

/-- Any given analytic pair can agree at only a discrete set of
parameters when its scaled slopes have the two opposite deck phases. -/
theorem flow_analytic_pair_collisions_discrete {T : ℝ} (hT : T ≠ 0)
    {I : Set ℝ} (hI : IsPreconnected I) (hlarge : Ioi (1:ℝ) ⊆ I)
    {f g : ℝ → ℝ} (hAf : AnalyticOnNhd ℝ f I) (hAg : AnalyticOnNhd ℝ g I) {L₀ L₁ : ℝ}
    (h₀ : L₀ ∈ Set.range (fun j : ℤ => flowFrequency T 0 j ^ 2))
    (h₁ : L₁ ∈ Set.range (fun j : ℤ => flowFrequency T Real.pi j ^ 2))
    (hf : Tendsto (fun r => r*(f r⁻¹+1)) (𝓝[>] 0) (𝓝 L₀))
    (hg : Tendsto (fun r => r*(g r⁻¹+1)) (𝓝[>] 0) (𝓝 L₁)) :
    IsDiscrete ({s | f s = g s} ∩ I) := by
  apply isDiscrete_of_codiscreteWithin
  exact (hAf.eqOn_or_eventually_ne_of_preconnected hAg hI).resolve_left
    (no_global_flow_branch_match hT hlarge h₀ h₁ hf hg)

theorem flow_branch_list_collisions_countable {T : ℝ} (hT : T ≠ 0)
    {I : Set ℝ} (hI : IsPreconnected I) (hlarge : Ioi (1:ℝ) ⊆ I)
    (f g : ℕ → ℝ → ℝ) (hAf : ∀ i, AnalyticOnNhd ℝ (f i) I) (hAg : ∀ i, AnalyticOnNhd ℝ (g i) I)
    (Lf Lg : ℕ → ℝ) (hLf : ∀ i, Lf i ∈ Set.range (fun j : ℤ => flowFrequency T 0 j ^ 2))
    (hLg : ∀ i, Lg i ∈ Set.range (fun j : ℤ => flowFrequency T Real.pi j ^ 2))
    (hf : ∀ i, Tendsto (fun r => r*(f i r⁻¹+1)) (𝓝[>] 0) (𝓝 (Lf i)))
    (hg : ∀ i, Tendsto (fun r => r*(g i r⁻¹+1)) (𝓝[>] 0) (𝓝 (Lg i))) :
    {s ∈ I | ∃ i j, f i s = g j s}.Countable := by
  have hc (i j : ℕ) : ({s | f i s = g j s} ∩ I).Countable :=
    IsLindelof.of_coe.countable_of_isDiscrete
      (flow_analytic_pair_collisions_discrete hT hI hlarge (hAf i) (hAg j) (hLf i) (hLg j) (hf i) (hg j))
  apply (countable_iUnion (fun i => countable_iUnion (hc i))).mono
  rintro s ⟨hs,i,j,hij⟩
  exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,hij,hs⟩⟩

private theorem compact_branch_equalities_finite {I J : Set ℝ} (hJI : J ⊆ I)
    (hJ : IsCompact J) {f g : ℝ → ℝ} (hf : ContinuousOn f I) (hg : ContinuousOn g I)
    (hDisc : IsDiscrete ({s | f s = g s} ∩ I)) : ({s | f s = g s} ∩ J).Finite := by
  let _ : CompactSpace J := isCompact_iff_compactSpace.mp hJ
  let S : Set J := {s | f s = g s}
  have hClosed : IsClosed S :=
    isClosed_eq (continuousOn_iff_continuous_domRestrict.mp (hf.mono hJI))
      (continuousOn_iff_continuous_domRestrict.mp (hg.mono hJI))
  have hCompact := hClosed.isCompact.image continuous_subtype_val
  have hEq : Subtype.val '' S = {s | f s = g s} ∩ J := by
    ext s
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨hv,v.property⟩
    · rintro ⟨hs,hJ'⟩
      exact ⟨⟨s,hJ'⟩,hs,rfl⟩
  rw [hEq] at hCompact
  exact hCompact.finite (hDisc.mono (fun _ hs => ⟨hs.1,hJI hs.2⟩))

/-- On a compact adjustment window, any energy cutoff whose collisions
are covered by finitely many branch labels has only finitely many
exceptional parameters. -/
theorem flow_branch_window_collisions_finite {T : ℝ} (hT : T ≠ 0)
    {I J : Set ℝ} (hI : IsPreconnected I) (hlarge : Ioi (1:ℝ) ⊆ I)
    (hJI : J ⊆ I) (hJ : IsCompact J) (E : ℝ)
    (f g : ℕ → ℝ → ℝ) (hAf : ∀ i, AnalyticOnNhd ℝ (f i) I) (hAg : ∀ i, AnalyticOnNhd ℝ (g i) I)
    (Lf Lg : ℕ → ℝ) (hLf : ∀ i, Lf i ∈ Set.range (fun j : ℤ => flowFrequency T 0 j ^ 2))
    (hLg : ∀ i, Lg i ∈ Set.range (fun j : ℤ => flowFrequency T Real.pi j ^ 2))
    (hf : ∀ i, Tendsto (fun r => r*(f i r⁻¹+1)) (𝓝[>] 0) (𝓝 (Lf i)))
    (hg : ∀ i, Tendsto (fun r => r*(g i r⁻¹+1)) (𝓝[>] 0) (𝓝 (Lg i)))
    (P : Finset (ℕ × ℕ)) (hPanel : ∀ s ∈ J, (∃ i j, f i s = g j s ∧ f i s ≤ E) →
      ∃ p ∈ P, f p.1 s = g p.2 s) :
    {s ∈ J | ∃ i j, f i s = g j s ∧ f i s ≤ E}.Finite := by
  have hFinite (p : ℕ × ℕ) : ({s | f p.1 s = g p.2 s} ∩ J).Finite :=
    compact_branch_equalities_finite hJI hJ (hAf p.1).continuousOn (hAg p.2).continuousOn
      (flow_analytic_pair_collisions_discrete hT hI hlarge (hAf p.1) (hAg p.2)
        (hLf p.1) (hLg p.2) (hf p.1) (hg p.2))
  apply (P.finite_toSet.biUnion (fun p _ => hFinite p)).subset
  rintro s ⟨hs,hColl⟩
  obtain ⟨p,hp,he⟩ := hPanel s hs hColl
  exact mem_iUnion.mpr ⟨p,mem_iUnion.mpr ⟨hp,he,hs⟩⟩

end PeriodicAcoustic.Class197
