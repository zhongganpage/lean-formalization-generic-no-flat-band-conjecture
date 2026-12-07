import FlatBands.AnalyticBranches
import FlatBands.Comparison
import FlatBands.Theorem1

open Filter Set
open scoped Topology

namespace FlatBands

/-- Local spectral exclusion for an energy absent from the comparison set. -/
def HasOpenComparisonComplement (I : Set ℝ) (left right : ℝ → Set ℝ) : Prop :=
  ∀ p : ℝ × ℝ, p.1 ∈ I → p ∉ comparisonSet I left right →
    (comparisonSet I left right)ᶜ ∈ 𝓝 p

/-- Spectral exclusion in the ambient parameter-energy plane, at admissible points. -/
theorem absent_energy_mem_nhds {I : Set ℝ} {energy : ℝ → Set ℝ} (hI : IsOpen I)
    (hgraph : IsClosed {p : I × ℝ | p.2 ∈ energy p.1.val})
    {s E : ℝ} (hs : s ∈ I) (hE : E ∉ energy s) :
    {p : ℝ × ℝ | p.2 ∉ energy p.1} ∈ 𝓝 (s, E) := by
  let S : Set (I × ℝ) := {p | p.2 ∉ energy p.1.val}
  let f : I × ℝ → ℝ × ℝ := Prod.map Subtype.val id
  have hopen : IsOpen (f '' S) :=
    (hI.isOpenMap_subtype_val.prodMap IsOpenMap.id) _ hgraph.isOpen_compl
  exact Filter.mem_of_superset (hopen.mem_nhds ⟨(⟨s, hs⟩, E), hE, rfl⟩) (by
    rintro _ ⟨p, hp, rfl⟩
    exact hp)

theorem hasOpenComparisonComplement_of_isClosedGraph {I : Set ℝ} {left right : ℝ → Set ℝ}
    (hI : IsOpen I) (hL : IsClosed {p : I × ℝ | p.2 ∈ left p.1.val})
    (hR : IsClosed {p : I × ℝ | p.2 ∈ right p.1.val}) :
    HasOpenComparisonComplement I left right := by
  rintro ⟨s, E⟩ hs he
  have h : E ∉ left s ∨ E ∉ right s := by
    by_contra! hh
    exact he ⟨hs, hh.1, hh.2⟩
  rcases h with h | h
  · exact Filter.mem_of_superset (absent_energy_mem_nhds hI hL hs h) (fun _ h' hc => h' hc.2.1)
  · exact Filter.mem_of_superset (absent_energy_mem_nhds hI hR hs h) (fun _ h' hc => h' hc.2.2)

theorem mem_energy_of_tendsto_left {I : Set ℝ} {energy : ℝ → Set ℝ} (hI : IsOpen I)
    (hgraph : IsClosed {p : I × ℝ | p.2 ∈ energy p.1.val})
    {s E : ℝ} (hs : s ∈ I) {f : ℝ → ℝ} (hf : Tendsto f (𝓝[<] s) (𝓝 E))
    (he : ∀ᶠ t in 𝓝[<] s, f t ∈ energy t) : E ∈ energy s := by
  by_contra hn
  have hid : Tendsto (fun t : ℝ => t) (𝓝[<] s) (𝓝 s) := nhdsWithin_le_nhds
  have hlim : Tendsto (fun t => (t, f t)) (𝓝[<] s) (𝓝 (s, E)) := hid.prodMk_nhds hf
  have hfalse : ∀ᶠ t in 𝓝[<] s, False := by
    filter_upwards [he, hlim.eventually (absent_energy_mem_nhds hI hgraph hs hn)] with t het hn
    exact hn het
  obtain ⟨_, h⟩ := hfalse.exists
  exact h

theorem HasLocalAnalyticClusters.restrict {I J : Set ℝ} {energy : ℝ → Set ℝ}
    (h : HasLocalAnalyticClusters energy I) (hJ : IsOpen J) (hJI : J ⊆ I) :
    HasLocalAnalyticClusters energy J := by
  intro s hs E hE
  obtain ⟨r, δ, gs, hr, hδ, _, hg, hc⟩ := h s (hJI hs) E hE
  obtain ⟨a, b, ⟨has, hsb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hJ.mem_nhds hs)
  let ρ := min r (min (s - a) (b - s))
  have hρ : 0 < ρ := lt_min hr (lt_min (sub_pos.mpr has) (sub_pos.mpr hsb))
  have hρr : ρ ≤ r := min_le_left ..
  have hρa : ρ ≤ s - a := (min_le_right ..).trans (min_le_left ..)
  have hρb : ρ ≤ b - s := (min_le_right ..).trans (min_le_right ..)
  have hsub : Ioo (s - ρ) (s + ρ) ⊆ Ioo (s - r) (s + r) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨ρ, δ, gs, hρ, hδ, ?_, ?_, ?_⟩
  · intro t ht
    exact hab ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · intro f hf
    exact ⟨(hg f hf).1.mono hsub, fun t ht => (hg f hf).2 t (hsub ht)⟩
  · exact fun t ht => hc t (hsub ht)

/-- Branches of the two phases cannot agree throughout a nonempty interval. -/
def HaveDistinctLocalBranches (I : Set ℝ) (left right : ℝ → Set ℝ) : Prop :=
  ∀ ⦃a b : ℝ⦄, a < b → Ioo a b ⊆ I → ∀ f g : ℝ → ℝ,
    IsAnalyticBranchOn left (Ioo a b) f →
    IsAnalyticBranchOn right (Ioo a b) g → ∃ x ∈ Ioo a b, f x ≠ g x

/-- It suffices to continue each individual local branch to a positive
parameter ray and to establish disjoint slope sets there. -/
theorem distinctLocalBranches_of_axial_continuation {I : Set ℝ} {left right : ℝ → Set ℝ}
    (hL : ∀ ⦃a b : ℝ⦄, a < b → Ioo a b ⊆ I → ∀ f,
      IsAnalyticBranchOn left (Ioo a b) f →
        ∃ F : ℝ → ℝ, AnalyticOnNhd ℝ F (Ioi a) ∧ EqOn F f (Ioo a b) ∧
          ∃ l ∈ axialSpectrum 0, Tendsto (fun s => F s / s) atTop (𝓝 l))
    (hR : ∀ ⦃a b : ℝ⦄, a < b → Ioo a b ⊆ I → ∀ g,
      IsAnalyticBranchOn right (Ioo a b) g →
        ∃ G : ℝ → ℝ, AnalyticOnNhd ℝ G (Ioi a) ∧ EqOn G g (Ioo a b) ∧
          ∃ l ∈ axialSpectrum Real.pi, Tendsto (fun s => G s / s) atTop (𝓝 l)) :
    HaveDistinctLocalBranches I left right := by
  intro a b hab hsub f g hf hg
  obtain ⟨F, hF, hFf, hsF⟩ := hL hab hsub f hf
  obtain ⟨G, hG, hGg, hsG⟩ := hR hab hsub g hg
  by_contra! heq
  obtain ⟨s, hs⟩ := nonempty_Ioo.mpr hab
  have hFG : EqOn F G (Ioi a) := by
    apply hF.eqOn_of_preconnected_of_eventuallyEq hG isPreconnected_Ioi hs.1
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    exact (hFf ht).trans ((heq t ht).trans (hGg ht).symm)
  obtain ⟨l, hl, hlim⟩ := hsF
  obtain ⟨q, hq, hlim'⟩ := hsG
  have hevent : (fun s => F s / s) =ᶠ[atTop] (fun s => G s / s) := by
    filter_upwards [eventually_gt_atTop a] with t ht
    rw [hFG ht]
  have hlq : l = q := tendsto_nhds_unique (hlim.congr' hevent) hlim'
  exact Set.disjoint_left.mp axialSpectrum_zero_disjoint_pi hl (hlq.symm ▸ hq)

/-- Local finite cluster descriptions suffice for the comparison theorem. -/
theorem locallyFinite_comparison_of_clusters {I : Set ℝ} {left right : ℝ → Set ℝ}
    (hgap : HasOpenComparisonComplement I left right)
    (hleft : HasLocalAnalyticClusters left I) (hright : HasLocalAnalyticClusters right I)
    (hsep : HaveDistinctLocalBranches I left right) :
    ∀ p : ℝ × ℝ, p.1 ∈ I → ∃ U ∈ 𝓝 p, (comparisonSet I left right ∩ U).Finite := by
  classical
  rintro ⟨s, E⟩ hs
  by_cases hp : (s, E) ∈ comparisonSet I left right
  · obtain ⟨rL, δL, L, hrL, hδL, hIL, hL, hLc⟩ := hleft s hs E hp.2.1
    obtain ⟨rR, δR, R, hrR, hδR, hIR, hR, hRc⟩ := hright s hs E hp.2.2
    let r := min rL rR
    let δ := min δL δR
    let J := Icc (s - r / 2) (s + r / 2)
    let I' := Ioo (s - r) (s + r)
    have hr : 0 < r := lt_min hrL hrR
    have hδ : 0 < δ := lt_min hδL hδR
    have hIJ : J ⊆ I' := by
      intro t ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hsubL : I' ⊆ Ioo (s - rL) (s + rL) := by
      intro t ht
      have hmin : r ≤ rL := min_le_left ..
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hsubR : I' ⊆ Ioo (s - rR) (s + rR) := by
      intro t ht
      have hmin : r ≤ rR := min_le_right ..
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨J ×ˢ Ioo (E - δ) (E + δ), ?_, ?_⟩
    · exact prod_mem_nhds
        (Icc_mem_nhds (by linarith) (by linarith)) (Ioo_mem_nhds (by linarith) (by linarith))
    · let crossings (fg : ↥(L : Set (ℝ → ℝ)) × ↥(R : Set (ℝ → ℝ))) : Set (ℝ × ℝ) :=
        (fun t => (t, fg.1.val t)) '' {t | t ∈ J ∧ fg.1.val t = fg.2.val t}
      have hfin (fg : ↥(L : Set (ℝ → ℝ)) × ↥(R : Set (ℝ → ℝ))) : (crossings fg).Finite := by
        have hf : IsAnalyticBranchOn left I' fg.1.val :=
          ⟨(hL _ fg.1.prop).1.mono hsubL, fun t ht => (hL _ fg.1.prop).2 t (hsubL ht)⟩
        have hg : IsAnalyticBranchOn right I' fg.2.val :=
          ⟨(hR _ fg.2.prop).1.mono hsubR, fun t ht => (hR _ fg.2.prop).2 t (hsubR ht)⟩
        exact (finite_eqOn_compact_of_analytic isPreconnected_Ioo isCompact_Icc hIJ
          hf.1 hg.1 (hsep (by linarith) (hsubL.trans hIL) _ _ hf hg)).image _
      refine (finite_iUnion hfin).subset ?_
      rintro ⟨t, e⟩ ⟨he, ht, heW⟩
      have hw : |e - E| < δ := abs_lt.mpr ⟨by linarith [heW.1], by linarith [heW.2]⟩
      obtain ⟨f, hf, hef⟩ := hLc t (hsubL (hIJ ht)) e he.2.1
        (hw.trans_le (min_le_left ..))
      obtain ⟨g, hg, heg⟩ := hRc t (hsubR (hIJ ht)) e he.2.2
        (hw.trans_le (min_le_right ..))
      exact mem_iUnion.2 ⟨(⟨f, hf⟩, ⟨g, hg⟩), t, ⟨ht, hef.symm.trans heg⟩,
        Prod.ext rfl hef.symm⟩
  · refine ⟨(comparisonSet I left right)ᶜ, hgap _ hs hp, ?_⟩
    simp

/-- Compactness upgrades finite neighborhoods to finiteness on compact rectangles. -/
theorem finite_rectangles_of_locallyFinite {I : Set ℝ} {S : Set (ℝ × ℝ)}
    (hlocal : ∀ p : ℝ × ℝ, p.1 ∈ I → ∃ U ∈ 𝓝 p, (S ∩ U).Finite)
    {J W : Set ℝ} (hJ : IsCompact J) (hJI : J ⊆ I) (hW : IsCompact W) :
    (S ∩ (J ×ˢ W)).Finite := by
  classical
  let K := J ×ˢ W
  have hU (p : K) : ∃ U ∈ 𝓝 (p : ℝ × ℝ), (S ∩ U).Finite :=
    hlocal p (hJI p.2.1)
  choose U hUn hUf using hU
  obtain ⟨t, ht⟩ := (hJ.prod hW).elim_finite_subcover
    (fun p : K => interior (U p)) (fun _ => isOpen_interior)
    (fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, mem_interior_iff_mem_nhds.2 (hUn ⟨p, hp⟩)⟩)
  refine (t.finite_toSet.biUnion (fun p _ => hUf p)).subset ?_
  intro p hp
  obtain ⟨i, hi, hpU⟩ := mem_iUnion₂.1 (ht hp.2)
  exact mem_iUnion₂.2 ⟨i, hi, hp.1, interior_subset hpU⟩

/-- Joint local finiteness on an open parameter interval implies finiteness
on compact parameter sets with bounded energies, and countable projections. -/
theorem finite_bdd_rectangles_and_countable_of_locallyFinite {I : Set ℝ} {S : Set (ℝ × ℝ)}
    (hI : IsOpen I) (hSI : S ⊆ I ×ˢ univ)
    (hlocal : ∀ p : ℝ × ℝ, p.1 ∈ I → ∃ U ∈ 𝓝 p, (S ∩ U).Finite) :
    (∀ ⦃J W : Set ℝ⦄, IsCompact J → J ⊆ I → BddBelow W → BddAbove W →
      (S ∩ (J ×ˢ W)).Finite) ∧ (Prod.fst '' S).Countable := by
  refine ⟨?_, Set.Countable.image
    (countable_of_finite_rectangles hI hSI (fun {_ _} => finite_rectangles_of_locallyFinite hlocal)) _⟩
  intro J W hJ hJI hwl hwu
  obtain ⟨l, hl⟩ := hwl
  obtain ⟨u, hu⟩ := hwu
  exact (finite_rectangles_of_locallyFinite hlocal hJ hJI (isCompact_Icc (a := l) (b := u))).subset
    (fun p hp => ⟨hp.1, hp.2.1, hl hp.2.2, hu hp.2.2⟩)

/-- Local finiteness is preserved when undoing a fixed energy shift. -/
theorem locallyFinite_of_energy_shift {I : Set ℝ} {S T : Set (ℝ × ℝ)} (M : ℝ)
    (hT : ∀ p : ℝ × ℝ, p.1 ∈ I → ∃ U ∈ 𝓝 p, (T ∩ U).Finite)
    (hS : ∀ p ∈ S, (p.1, p.2 + M) ∈ T) :
    ∀ p : ℝ × ℝ, p.1 ∈ I → ∃ U ∈ 𝓝 p, (S ∩ U).Finite := by
  let f : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, p.2 + M)
  have hcont : Continuous f := continuous_fst.prodMk (continuous_snd.add continuous_const)
  have hinj : Function.Injective f := by
    intro p q hpq
    have h₁ : (f p).1 = (f q).1 := congrArg Prod.fst hpq
    have h₂ : (f p).2 = (f q).2 := congrArg Prod.snd hpq
    exact Prod.ext h₁ (add_right_cancel h₂)
  intro p hp
  obtain ⟨U, hU, hfin⟩ := hT (f p) hp
  refine ⟨f ⁻¹' U, hcont.continuousAt.preimage_mem_nhds hU, ?_⟩
  exact (hfin.preimage hinj.injOn).subset (fun q hq => ⟨hS q hq.1, hq.2⟩)

end FlatBands
