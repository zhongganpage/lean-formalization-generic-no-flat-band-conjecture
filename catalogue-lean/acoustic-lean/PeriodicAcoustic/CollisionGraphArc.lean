import PeriodicAcoustic.CollisionCondensation
import Mathlib.Analysis.Real.Cardinality

/-! An ordinary continuous local graph of collisions survives the removal
of all points having just countably many nearby collision parameters. -/

open Set Filter Topology
namespace PeriodicAcoustic

theorem collisionCondensation_of_graph_germ {S : Set (ℝ×ℝ)} {f : ℝ → ℝ} {t : ℝ}
    (hf : ContinuousAt f t) (hg : ∀ᶠ s in 𝓝 t, (s,f s) ∈ S) : (t,f t) ∈ collisionCondensation S := by
  intro U ho hu hc
  have he : ∀ᶠ s in 𝓝 t, (s,f s) ∈ U := (continuousAt_id.prodMk hf) (ho.mem_nhds hu)
  obtain ⟨l,r,ht,hlr⟩ := mem_nhds_iff_exists_Ioo_subset.mp (he.and hg)
  have hi : Ioo l r ⊆ Prod.fst '' (U ∩ S) :=
    fun s hs => ⟨(s,f s),hlr hs,rfl⟩
  exact (not_le_of_gt (ht.1.trans ht.2)) (Cardinal.Real.Ioo_countable_iff.mp (hc.mono hi))

/-- A forward arc attached to each persistent point suffices. It may use a
different graph at each point. The radius can vary throughout the set. -/
theorem forwardCollisionBound_of_graph_arc {S : Set (ℝ×ℝ)} {t₀ t₁ C : ℝ}
    (h : ∀ t e, (t,e) ∈ collisionCondensation S → t₀ ≤ t → t<t₁ →
      ∃ r > t, ∃ f : ℝ → ℝ, ∀ s ∈ Ioo t r, ContinuousAt f s ∧ (s,f s) ∈ S ∧
        f s ≤ e*Real.exp (C*(s-t))) : ForwardCollisionBound (collisionCondensation S) t₀ t₁ C := by
  intro t e hp ht ht₁
  obtain ⟨r,hr,f,hf⟩ := h t e hp ht ht₁
  obtain ⟨s,hs,hs'⟩ := exists_between (lt_min hr ht₁)
  have hm : s ∈ Ioo t r := ⟨hs,lt_of_lt_of_le hs' (min_le_left _ _)⟩
  have hfs := hf s hm
  refine ⟨s,⟨hs,hs'.le.trans (min_le_right _ _)⟩,f s,collisionCondensation_of_graph_germ hfs.1 ?_,hfs.2.2⟩
  filter_upwards [isOpen_Ioo.mem_nhds hm] with u hu
  exact (hf u hu).2.1

/-- A finite-cluster resultant need only guarantee existence of *some*
raw collision below the energy bound at each nearby parameter. Choosing
one parameter outside the discarded projection makes every collision
over it persistent; no continuous choice of the energy is needed. -/
theorem forwardCollisionBound_of_local_collisions {S : Set (ℝ×ℝ)} {t₀ t₁ C : ℝ}
    (h : ∀ t e, (t,e) ∈ collisionCondensation S → t₀ ≤ t → t<t₁ →
      ∃ r > t, ∀ s ∈ Ioo t r, ∃ f, (s,f) ∈ S ∧ f ≤ e*Real.exp (C*(s-t))) :
    ForwardCollisionBound (collisionCondensation S) t₀ t₁ C := by
  intro t e hp ht ht₁
  obtain ⟨r,hr,hf⟩ := h t e hp ht ht₁
  have hi : ¬ (Ioo t (min r t₁)).Countable :=
    fun hc => (not_le_of_gt (lt_min hr ht₁)) (Cardinal.Real.Ioo_countable_iff.mp hc)
  obtain ⟨s,hs,hn⟩ := Set.not_subset.mp
    (fun hh => hi ((collisionCondensation_discard_countable S).mono hh))
  obtain ⟨f,hf,hb⟩ := hf s ⟨hs.1,lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
  refine ⟨s,⟨hs.1,hs.2.le.trans (min_le_right _ _)⟩,f,?_,hb⟩
  by_contra hbad
  exact hn ⟨(s,f),⟨hf,hbad⟩,rfl⟩

theorem forwardCollisionBound_of_eventually_collisions {S : Set (ℝ×ℝ)} {t₀ t₁ C : ℝ}
    (h : ∀ t e, (t,e) ∈ collisionCondensation S → t₀ ≤ t → t<t₁ →
      ∀ᶠ s in 𝓝[>] t, ∃ f, (s,f) ∈ S ∧ f ≤ e*Real.exp (C*(s-t))) :
    ForwardCollisionBound (collisionCondensation S) t₀ t₁ C := by
  apply forwardCollisionBound_of_local_collisions
  intro t e hp ht ht₁
  obtain ⟨r,hr,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h t e hp ht ht₁)
  exact ⟨r,hr,fun _ hs => hsub hs⟩

end PeriodicAcoustic
