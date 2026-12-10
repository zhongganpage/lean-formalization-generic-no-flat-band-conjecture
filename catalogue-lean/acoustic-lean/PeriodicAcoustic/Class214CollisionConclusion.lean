import PeriodicAcoustic.AxialBranchLimit
import PeriodicAcoustic.GenericAnchor
import PeriodicAcoustic.PotentialFibre

/-! Conditional classification of collisions for the analytic,
exhaustive branch lists of the two literal paths. -/

noncomputable section

open Set Filter
open scoped Topology

namespace PeriodicAcoustic.Class214

/-- Distinct periodic and antiperiodic large-scale limits prevent a
branch identity, even when the branches cross at the original scale. -/
theorem scale_pair_collisions_discrete
    {I : Set ℝ} (hI : IsPreconnected I) (hLarge : Ioi (1 : ℝ) ⊆ I)
    {f g : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f I) (hg : AnalyticOnNhd ℝ g I)
    (s₀ : ℝ) {L₀ L₁ : ℝ}
    (hL₀ : L₀ ∈ axialSquareValues 0) (hL₁ : L₁ ∈ axialSquareValues Real.pi)
    (hfL : Tendsto (fun r => r*(f r⁻¹+s₀)) (𝓝[>] 0) (𝓝 L₀))
    (hgL : Tendsto (fun r => r*(g r⁻¹+s₀)) (𝓝[>] 0) (𝓝 L₁)) :
    IsDiscrete ({s | f s = g s} ∩ I) := by
  apply isDiscrete_of_codiscreteWithin
  refine (hf.eqOn_or_eventually_ne_of_preconnected hg hI).resolve_left ?_
  intro he
  apply axial_branches_near_zero_distinct hL₀ hL₁ hfL hgL
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with r hr
  have hr' : 1 < r⁻¹ := by rw [lt_inv_comm₀ zero_lt_one hr.1,inv_one]; exact hr.2
  rw [he (hLarge hr')]

private theorem compact_pair_collisions_finite {I J : Set ℝ} (hJI : J ⊆ I)
    (hJ : IsCompact J) {f g : ℝ → ℝ} (hf : ContinuousOn f I) (hg : ContinuousOn g I)
    (hDiscrete : IsDiscrete ({s | f s = g s} ∩ I)) :
    ({s | f s = g s} ∩ J).Finite := by
  let _ : CompactSpace J := isCompact_iff_compactSpace.mp hJ
  let S : Set J := {s | f s = g s}
  have hS : IsClosed S := isClosed_eq ((hf.mono hJI).domRestrict) ((hg.mono hJI).domRestrict)
  have hEq : Subtype.val '' S = {s | f s = g s} ∩ J := by
    ext s
    exact ⟨fun ⟨x,hx,hxs⟩ => hxs ▸ ⟨hx,x.property⟩,fun ⟨h₁,h₂⟩ => ⟨⟨s,h₂⟩,h₁,rfl⟩⟩
  have h := hS.isCompact.image continuous_subtype_val
  rw [hEq] at h
  exact h.finite (hDiscrete.mono (fun _ hs => ⟨hs.1,hJI hs.2⟩))

/-- The nonlinear path conclusion is an exact statement about common
physical Bloch energies once the analytic branch lists have been realized. -/
theorem scale_path_collisions_countable
    (A : ℝ → Field) (W : CellL2 →L[ℂ] CellL2) (k₀ k₁ : Phase)
    {I : Set ℝ} (hI : IsPreconnected I) (hLarge : Ioi (1 : ℝ) ⊆ I)
    (s₀ : ℝ) (f g : ℕ → ℝ → ℝ)
    (hf : ∀ i, AnalyticOnNhd ℝ (f i) I) (hg : ∀ i, AnalyticOnNhd ℝ (g i) I)
    (hfEnum : ∀ s ∈ I, ∀ E, PresentWithPotential (A s) W k₀ E ↔ ∃ i, f i s = E)
    (hgEnum : ∀ s ∈ I, ∀ E, PresentWithPotential (A s) W k₁ E ↔ ∃ i, g i s = E)
    (Lf Lg : ℕ → ℝ) (hLf : ∀ i, Lf i ∈ axialSquareValues 0)
    (hLg : ∀ i, Lg i ∈ axialSquareValues Real.pi)
    (hfL : ∀ i, Tendsto (fun r => r*(f i r⁻¹+s₀)) (𝓝[>] 0) (𝓝 (Lf i)))
    (hgL : ∀ i, Tendsto (fun r => r*(g i r⁻¹+s₀)) (𝓝[>] 0) (𝓝 (Lg i))) :
    {s ∈ I | ∃ E, PresentWithPotential (A s) W k₀ E ∧ PresentWithPotential (A s) W k₁ E}.Countable := by
  have hc (i j : ℕ) : ({s | f i s = g j s} ∩ I).Countable :=
    IsLindelof.of_coe.countable_of_isDiscrete (scale_pair_collisions_discrete hI hLarge
      (hf i) (hg j) s₀ (hLf i) (hLg j) (hfL i) (hgL j))
  refine (countable_iUnion (fun i => countable_iUnion (hc i))).mono ?_
  rintro s ⟨hs,E,he₀,he₁⟩
  obtain ⟨i,hi⟩ := (hfEnum s hs E).mp he₀
  obtain ⟨j,hj⟩ := (hgEnum s hs E).mp he₁
  exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,hi.trans hj.symm,hs⟩⟩

/-- Local finiteness follows once a compact scale and energy window has a
finite exhausting spectral label panel. -/
theorem scale_path_collisions_finite
    (A : ℝ → Field) (W : CellL2 →L[ℂ] CellL2) (k₀ k₁ : Phase)
    {I J : Set ℝ} (hI : IsPreconnected I) (hLarge : Ioi (1 : ℝ) ⊆ I)
    (hJI : J ⊆ I) (hJ : IsCompact J)
    (s₀ M : ℝ) (f g : ℕ → ℝ → ℝ)
    (hf : ∀ i, AnalyticOnNhd ℝ (f i) I) (hg : ∀ i, AnalyticOnNhd ℝ (g i) I)
    (Lf Lg : ℕ → ℝ) (hLf : ∀ i, Lf i ∈ axialSquareValues 0)
    (hLg : ∀ i, Lg i ∈ axialSquareValues Real.pi)
    (hfL : ∀ i, Tendsto (fun r => r*(f i r⁻¹+s₀)) (𝓝[>] 0) (𝓝 (Lf i)))
    (hgL : ∀ i, Tendsto (fun r => r*(g i r⁻¹+s₀)) (𝓝[>] 0) (𝓝 (Lg i)))
    (F G : Finset ℕ)
    (hfPanel : ∀ s ∈ J, ∀ E ≤ M, PresentWithPotential (A s) W k₀ E → ∃ i ∈ F, f i s = E)
    (hgPanel : ∀ s ∈ J, ∀ E ≤ M, PresentWithPotential (A s) W k₁ E → ∃ i ∈ G, g i s = E) :
    {s ∈ J | ∃ E ≤ M, PresentWithPotential (A s) W k₀ E ∧ PresentWithPotential (A s) W k₁ E}.Finite := by
  have hFinite (i j : ℕ) : ({s | f i s = g j s} ∩ J).Finite :=
    compact_pair_collisions_finite hJI hJ (hf i).continuousOn (hg j).continuousOn
      (scale_pair_collisions_discrete hI hLarge (hf i) (hg j) s₀ (hLf i) (hLg j) (hfL i) (hgL j))
  refine (F.finite_toSet.biUnion (fun i _ => G.finite_toSet.biUnion (fun j _ => hFinite i j))).subset ?_
  rintro s ⟨hs,E,hM,he₀,he₁⟩
  obtain ⟨i,hi,hiE⟩ := hfPanel s hs E hM he₀
  obtain ⟨j,hj,hjE⟩ := hgPanel s hs E hM he₁
  exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,mem_iUnion.mpr ⟨j,
    mem_iUnion.mpr ⟨hj,hiE.trans hjE.symm,hs⟩⟩⟩⟩

end PeriodicAcoustic.Class214
