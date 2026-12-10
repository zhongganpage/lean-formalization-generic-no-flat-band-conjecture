import PeriodicAcoustic.ComplexAnalyticSchur
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Compactness.Lindelof

/-! A proper one-dimensional holomorphic kernel locus is closed and discrete.
Its intersection with a compact set is finite, and its real trace is countable. -/

open Set Filter
open scoped Topology

namespace PeriodicAcoustic

/-- A chart whose defining function vanished identically near one point would
give the locus interior, and analytic continuation would then fill the plane. -/
theorem HasLocalHolomorphicTests.eventually_omitted_punctured {P : Set ℂ}
    (hP : HasLocalHolomorphicTests P) (hmiss : ∃ z, z ∉ P) (x : ℂ) :
    ∀ᶠ y in 𝓝[≠] x, y ∉ P := by
  obtain ⟨U, hx, hU, _, f, hf, htest⟩ := hP x
  rcases (hf x hx).eventually_eq_zero_or_eventually_ne_zero with hzero | hnonzero
  · have hnear : P ∈ 𝓝 x := by
      filter_upwards [hU.mem_nhds hx, hzero] with y hy hz
      exact (htest y hy).mpr hz
    have hfull : P = univ := analytic_zero_locus_of_nonempty_interior P (fun t => by
      obtain ⟨V, ht, ho, hc, g, hg, hh⟩ := hP t
      exact ⟨V, ht, ho, hc, g, hg.restrictScalars (𝕜 := ℝ), hh⟩)
      ⟨x, mem_interior_iff_mem_nhds.mpr hnear⟩
    obtain ⟨z, hz⟩ := hmiss
    exact (hz (hfull ▸ mem_univ z)).elim
  · filter_upwards [hnonzero, nhdsWithin_le_nhds (hU.mem_nhds hx)] with y hy hyU
    exact fun h => hy ((htest y hyU).mp h)

theorem HasLocalHolomorphicTests.closed_discrete_of_omitted {P : Set ℂ}
    (hP : HasLocalHolomorphicTests P) (hmiss : ∃ z, z ∉ P) : IsClosed P ∧ IsDiscrete P :=
  isClosed_and_discrete_iff.mpr fun x =>
    disjoint_principal_right.mpr (hP.eventually_omitted_punctured hmiss x)

theorem HasLocalHolomorphicTests.finite_on_compact_of_omitted {P : Set ℂ}
    (hP : HasLocalHolomorphicTests P) (hmiss : ∃ z, z ∉ P) {K : Set ℂ} (hK : IsCompact K) :
    (K ∩ P).Finite := by
  obtain ⟨hc, hd⟩ := hP.closed_discrete_of_omitted hmiss
  exact (hK.inter_right hc).finite (hd.mono inter_subset_right)

theorem HasLocalHolomorphicTests.countable_of_omitted {P : Set ℂ}
    (hP : HasLocalHolomorphicTests P) (hmiss : ∃ z, z ∉ P) : P.Countable :=
  (HereditarilyLindelofSpace.isLindelof P).countable_of_isDiscrete
    (hP.closed_discrete_of_omitted hmiss).2

theorem HasLocalHolomorphicTests.countable_real_trace_of_omitted {P : Set ℂ}
    (hP : HasLocalHolomorphicTests P) (hmiss : ∃ z, z ∉ P) :
    {t : ℝ | (t : ℂ) ∈ P}.Countable :=
  (hP.countable_of_omitted hmiss).preimage Complex.ofReal_injective

/-- Countably many individually omissible sectors leave only countably many
real parameters at which any sector can have a kernel. -/
theorem countable_real_union_of_omitted_sectors {ι : Type*} [Countable ι]
    (P : ι → Set ℂ) (hP : ∀ i, HasLocalHolomorphicTests (P i))
    (hmiss : ∀ i, ∃ z, z ∉ P i) :
    {t : ℝ | ∃ i, (t : ℂ) ∈ P i}.Countable := by
  simpa only [← ofPred_exists] using countable_iUnion (fun i =>
    (hP i).countable_real_trace_of_omitted (hmiss i))

/-- One real phase in any uncountable search set avoids every sector. -/
theorem exists_simultaneous_real_omission {ι : Type*} [Countable ι]
    (P : ι → Set ℂ) (hP : ∀ i, HasLocalHolomorphicTests (P i))
    (hmiss : ∀ i, ∃ z, z ∉ P i) {I : Set ℝ} (hI : ¬ I.Countable) :
    ∃ t ∈ I, ∀ i, (t : ℂ) ∉ P i := by
  by_contra! hall
  exact hI ((countable_real_union_of_omitted_sectors P hP hmiss).mono hall)

end PeriodicAcoustic
