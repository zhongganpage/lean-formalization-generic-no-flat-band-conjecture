import PeriodicAcoustic.CollisionPropagation
import Mathlib.Topology.Bases

/-! The points at which uncountably many distinct parameter values occur
in every neighborhood. Countability is tested after projection, so vertical
fibres cannot introduce spurious persistent collisions. -/

open Set TopologicalSpace Filter
namespace PeriodicAcoustic

def collisionCondensation (S : Set (ℝ×ℝ)) : Set (ℝ×ℝ) :=
  {p | ∀ U, IsOpen U → p ∈ U → ¬ (Prod.fst '' (U ∩ S)).Countable}

theorem collisionCondensation_closed (S : Set (ℝ×ℝ)) : IsClosed (collisionCondensation S) := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_forall_mem_open.mpr
  intro p hp
  change ¬ ∀ U, IsOpen U → p ∈ U → ¬ (Prod.fst '' (U ∩ S)).Countable at hp
  push Not at hp
  obtain ⟨U,ho,hu,hct⟩ := hp
  exact ⟨U,fun _ hx h => h U ho hx hct,ho,hu⟩

theorem collisionCondensation_subset {S : Set (ℝ×ℝ)} (hs : IsClosed S) : collisionCondensation S ⊆ S := by
  intro p hp; by_contra hn
  have h := hp Sᶜ hs.isOpen_compl hn
  simp at h

theorem collisionCondensation_discard_countable (S : Set (ℝ×ℝ)) :
    (Prod.fst '' (S \ collisionCondensation S)).Countable := by
  let b := countableBasis (ℝ×ℝ)
  let bad := {U ∈ b | (Prod.fst '' (U ∩ S)).Countable}
  have hb : bad.Countable := (countable_countableBasis _).mono (fun _ h => h.1)
  have hall : (⋃ U ∈ bad, Prod.fst '' (U ∩ S)).Countable := hb.biUnion (fun _ h => h.2)
  apply hall.mono
  rintro _ ⟨p,⟨hp,hn⟩,rfl⟩
  change ¬ ∀ U, IsOpen U → p ∈ U → ¬ (Prod.fst '' (U ∩ S)).Countable at hn
  push Not at hn
  obtain ⟨U,ho,hu,hct⟩ := hn
  obtain ⟨V,hV,hpV,hVU⟩ := (isBasis_countableBasis _).isOpen_iff.mp ho p hu
  have hbad : V ∈ bad := ⟨hV,hct.mono (image_mono (inter_subset_inter_left S hVU))⟩
  exact mem_biUnion hbad ⟨p,⟨hpV,hp⟩,rfl⟩

/-- Cleaning preserves the uncountability of nearby parameters at each
persistent point. -/
theorem collisionCondensation_locally_uncountable {S : Set (ℝ×ℝ)} {p : ℝ×ℝ}
    (hp : p ∈ collisionCondensation S) {U : Set (ℝ×ℝ)} (hU : IsOpen U) (hu : p ∈ U) :
    ¬ (Prod.fst '' (U ∩ collisionCondensation S)).Countable := by
  intro hc
  apply hp U hU hu
  apply (hc.union (collisionCondensation_discard_countable S)).mono
  rintro _ ⟨x,hx,rfl⟩
  by_cases hm : x ∈ collisionCondensation S
  · exact Or.inl ⟨x,⟨hx.1,hm⟩,rfl⟩
  · exact Or.inr ⟨x,⟨hx.2,hm⟩,rfl⟩

/-- Once the persistent collisions admit forward steps, an endpoint
free of collisions forces the entire parameter projection on the slab to
be countable. -/
theorem collisionParameters_countable_of_forward_condensation {S : Set (ℝ×ℝ)} (hS : IsClosed S)
    (hpos : ∀ p ∈ S, 0 ≤ p.2) (t₀ t₁ C : ℝ)
    (hstep : ForwardCollisionBound (collisionCondensation S) t₀ t₁ C)
    (hend : ∀ e, (t₁,e) ∉ S) :
    (Prod.fst '' {p ∈ S | p.1 ∈ Icc t₀ t₁}).Countable := by
  apply (collisionCondensation_discard_countable S).mono
  apply image_mono
  intro p hp
  refine ⟨hp.1,fun h => ?_⟩
  have forward : ForwardCollisionBound (collisionCondensation S) p.1 t₁ C :=
    fun t e he ht => hstep t e he (hp.2.1.trans ht)
  obtain ⟨e,he,_,_⟩ := closed_collision_propagates (collisionCondensation_closed S)
    (fun x hx => hpos x (collisionCondensation_subset hS hx)) hp.2.2 h forward
  exact hend e (collisionCondensation_subset hS he)

end PeriodicAcoustic
