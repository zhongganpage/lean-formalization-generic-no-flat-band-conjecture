import PeriodicAcoustic.CollisionCondensation
import PeriodicAcoustic.CollisionPropagation
import Mathlib.Topology.Algebra.Module.Cardinality

/-! Forward continuation with a uniform energy drop on an unbounded
parameter interval. -/

noncomputable section

open Set Filter
open scoped Topology

namespace PeriodicAcoustic

/-- Each forward step decreases the energy by at least the stated rate
times the step length. -/
def ForwardCollisionDrop (P : Set (ℝ × ℝ)) (t₀ t₁ c : ℝ) : Prop :=
  ∀ t e, (t,e) ∈ P → t₀ ≤ t → t < t₁ →
    ∃ t' ∈ Ioc t t₁, ∃ e', (t',e') ∈ P ∧ e' ≤ e - c * (t'-t)

/-- Adding `c * (t - t₀)` to the energy changes linear decline into a
nonincreasing cap. The closed-set propagation theorem then applies. -/
theorem closed_collision_propagates_with_drop {P : Set (ℝ × ℝ)} (hP : IsClosed P)
    (hpos : ∀ p ∈ P, 0 ≤ p.2) {t₀ t₁ E c : ℝ} (hc : 0 ≤ c) (ht : t₀ ≤ t₁)
    (hstart : (t₀,E) ∈ P) (hstep : ForwardCollisionDrop P t₀ t₁ c) :
    ∃ e, (t₁,e) ∈ P ∧ 0 ≤ e ∧ e ≤ E - c * (t₁-t₀) := by
  let φ (p : ℝ × ℝ) := (p.1, p.2 - c * (p.1 - t₀))
  let Q := Prod.fst ⁻¹' Ici t₀ ∩ φ ⁻¹' P
  have hQ : IsClosed Q := (isClosed_Ici.preimage continuous_fst).inter (hP.preimage (by fun_prop))
  have hQpos (p : ℝ × ℝ) (hp : p ∈ Q) : 0 ≤ p.2 := by
    have he : 0 ≤ p.2 - c * (p.1 - t₀) := hpos (φ p) hp.2
    linarith only [he, mul_nonneg hc (sub_nonneg.mpr hp.1)]
  have hQstart : (t₀, E) ∈ Q := by
    refine ⟨by change t₀ ≤ t₀; exact le_rfl, ?_⟩
    change (t₀, E - c * (t₀-t₀)) ∈ P
    simpa using hstart
  have hQstep : ForwardCollisionBound Q t₀ t₁ 0 := by
    intro t e hp ht₀ ht₁
    obtain ⟨s, hs, f, hf, hb⟩ := hstep t (e - c * (t-t₀)) hp.2 ht₀ ht₁
    refine ⟨s, hs, f + c * (s-t₀), ⟨ht₀.trans hs.1.le, ?_⟩, ?_⟩
    · change (s, f + c * (s-t₀) - c * (s-t₀)) ∈ P
      simpa only [add_sub_cancel_right] using hf
    · simp only [zero_mul, Real.exp_zero, mul_one]
      linarith only [hb, mul_sub c s t, mul_sub c t t₀, mul_sub c s t₀]
  obtain ⟨z, hz, _, hcap⟩ := closed_collision_propagates hQ hQpos ht hQstart hQstep
  have he : (t₁, z - c * (t₁-t₀)) ∈ P := hz.2
  exact ⟨_, he, hpos _ he, sub_le_sub_right (by simpa using hcap) _⟩

/-- A nonnegative closed correspondence whose retained collisions always
advance with a fixed positive energy drop has countable parameter projection. -/
theorem countable_projection_of_uniform_collision_drop {S : Set (ℝ × ℝ)} (hS : IsClosed S)
    (hpos : ∀ p ∈ S, 0 ≤ p.2) {c : ℝ} (hc : 0 < c)
    (hraw : ∀ t e, (t,e) ∈ collisionCondensation S →
      ∀ᶠ s in 𝓝[>] t, ∃ f, (s,f) ∈ S ∧ f ≤ e - c * (s-t)) : (Prod.fst '' S).Countable := by
  let P := collisionCondensation S
  have hP : IsClosed P := collisionCondensation_closed S
  have hPS : P ⊆ S := collisionCondensation_subset hS
  have hPpos (p : ℝ × ℝ) (hp : p ∈ P) := hpos p (hPS hp)
  have hdrop (t₀ t₁ : ℝ) : ForwardCollisionDrop P t₀ t₁ c := by
    intro t e hp _ ht₁
    let E := Prod.fst '' (S \ P)
    have hE : E.Countable := collisionCondensation_discard_countable S
    have hwin : ∀ᶠ s in 𝓝[>] t, s ∈ Ioo t t₁ := Ioo_mem_nhdsGT ht₁
    obtain ⟨b, hb, hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ((hraw t e hp).and hwin)
    obtain ⟨s, hs, hnot⟩ := dense_iff_inter_open.mp (hE.dense_compl ℝ)
      (Ioo t b) isOpen_Ioo (nonempty_Ioo.mpr hb)
    obtain ⟨⟨f, hfs, hcap⟩, hs'⟩ := hb' hs
    refine ⟨s, ⟨hs'.1, hs'.2.le⟩, f, ?_, hcap⟩
    by_contra hb
    exact hnot ⟨(s,f), ⟨hfs, hb⟩, rfl⟩
  have hnil : P = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨t,e⟩ hp
    let T := t + (e+1)/c
    have hT : t ≤ T := le_add_of_nonneg_right (div_nonneg (by linarith [hPpos _ hp]) hc.le)
    obtain ⟨f, _, hnon, hf⟩ := closed_collision_propagates_with_drop hP hPpos hc.le hT hp (hdrop t T)
    have hcap : e - c * (T-t) = -1 := by dsimp [T]; field_simp [hc.ne']; ring
    linarith only [hnon, hf, hcap]
  simpa only [P, hnil, sdiff_empty] using collisionCondensation_discard_countable S

end PeriodicAcoustic
