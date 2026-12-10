import PeriodicAcoustic.DescendingCollisionPropagation
import Mathlib.Analysis.Real.Cardinality

/-! Local persistence is incompatible with a uniform energy drop on a
finite corridor of sufficient length. -/

noncomputable section

open Set Filter
open scoped Topology

namespace PeriodicAcoustic

/-- If an energy can be continued arbitrarily close to itself for every
nearby parameter, the collision is a condensation point. -/
theorem collisionCondensation_of_local_persistence {S : Set (ℝ × ℝ)} {t E : ℝ}
    (hp : ∀ V ∈ 𝓝 E, ∀ᶠ s : ℝ in 𝓝 t, ∃ e ∈ V, (s,e) ∈ S) :
    (t,E) ∈ collisionCondensation S := by
  intro U hU ht hc
  obtain ⟨W,hW,V,hV,hprod⟩ := mem_nhds_prod_iff.mp (hU.mem_nhds ht)
  obtain ⟨a,b,hab,hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp ((hp V hV).and hW)
  have hh : Ioo a b ⊆ Prod.fst '' (U ∩ S) := by
    intro s hs
    obtain ⟨⟨e,he,hes⟩,hsW⟩ := hI hs
    exact ⟨(s,e), ⟨hprod ⟨hsW,he⟩,hes⟩,rfl⟩
  exact (not_lt_of_ge (Cardinal.Real.Ioo_countable_iff.mp (hc.mono hh))) (hab.1.trans hab.2)

/-- A drift bound restricted to one finite parameter corridor is enough
to rule out a persistent collision at its left end. -/
theorem not_mem_collisionCondensation_of_finite_drop {S : Set (ℝ × ℝ)} (hS : IsClosed S)
    (hpos : ∀ p ∈ S, 0 ≤ p.2) {t₀ t₁ E c : ℝ} (hc : 0 < c) (ht : t₀ ≤ t₁)
    (hend : E < c*(t₁-t₀))
    (hraw : ∀ t e, (t,e) ∈ collisionCondensation S → t ∈ Ico t₀ t₁ →
      ∀ᶠ s in 𝓝[>] t, ∃ f, (s,f) ∈ S ∧ f ≤ e-c*(s-t)) :
    (t₀,E) ∉ collisionCondensation S := by
  intro hstart
  let P := collisionCondensation S
  have hPS : P ⊆ S := collisionCondensation_subset hS
  have hdrop : ForwardCollisionDrop P t₀ t₁ c := by
    intro t e hp ht₀ ht₁
    let A := Prod.fst '' (S \ P)
    have hA : A.Countable := collisionCondensation_discard_countable S
    have hwin : ∀ᶠ s in 𝓝[>] t, s ∈ Ioo t t₁ := Ioo_mem_nhdsGT ht₁
    obtain ⟨b,hb,hi⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ((hraw t e hp ⟨ht₀,ht₁⟩).and hwin)
    obtain ⟨s,hs,hsA⟩ := dense_iff_inter_open.mp (hA.dense_compl ℝ) _ isOpen_Ioo (nonempty_Ioo.mpr hb)
    obtain ⟨⟨f,hf,hbound⟩,hs'⟩ := hi hs
    refine ⟨s,⟨hs'.1,hs'.2.le⟩,f,?_,hbound⟩
    by_contra h
    exact hsA ⟨(s,f),⟨hf,h⟩,rfl⟩
  obtain ⟨f,_,h₀,hupper⟩ := closed_collision_propagates_with_drop (collisionCondensation_closed S)
    (fun p hp => hpos p (hPS hp)) hc.le ht hstart hdrop
  linarith only [h₀,hupper,hend]

end PeriodicAcoustic
