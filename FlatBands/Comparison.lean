import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Data.Set.Countable
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# Comparing analytic branches in two fibres

The conclusions concern pairs of parameter and energy. The projection to
parameter space is countable.
-/

open Filter Set
open scoped Topology

namespace FlatBands

/-- The shared energies of two fibres, together with their parameters. -/
def comparisonSet (I : Set ℝ) (left right : ℝ → Set ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ I ∧ p.2 ∈ left p.1 ∧ p.2 ∈ right p.1}

/-- An energy is flat at a parameter if it belongs to every phase's energy set. -/
def flatPairs {Phase : Type*} (I : Set ℝ) (energy : Phase → ℝ → Set ℝ) :
    Set (ℝ × ℝ) :=
  {p | p.1 ∈ I ∧ ∀ k, p.2 ∈ energy k p.1}

theorem flatPairs_subset_comparisonSet {Phase : Type*} (I : Set ℝ)
    (energy : Phase → ℝ → Set ℝ) (k₀ k₁ : Phase) :
    flatPairs I energy ⊆ comparisonSet I (energy k₀) (energy k₁) := by
  intro p hp
  exact ⟨hp.1, hp.2 k₀, hp.2 k₁⟩

/-- Global analytic labels with a finite list of branches entering each window. -/
structure BranchFamily (I : Set ℝ) (energies : ℝ → Set ℝ) where
  branch : ℕ → ℝ → ℝ
  analytic : ∀ j, AnalyticOnNhd ℝ (branch j) I
  covers : ∀ ⦃s E : ℝ⦄, s ∈ I → E ∈ energies s → ∃ j, branch j s = E
  finiteBelow : ∀ ⦃J : Set ℝ⦄ (R : ℝ), IsCompact J → J ⊆ I →
    {j | ∃ s ∈ J, branch j s ≤ R}.Finite

/-- For monotone branches a window can be checked at the least point of its parameter set. -/
theorem finite_branches_below_of_monotone {I J : Set ℝ} (branch : ℕ → ℝ → ℝ)
    (hJ : IsCompact J) (hJI : J ⊆ I) (R : ℝ)
    (hmono : ∀ j, MonotoneOn (branch j) I)
    (hpoint : ∀ s ∈ I, {j | branch j s ≤ R}.Finite) :
    {j | ∃ s ∈ J, branch j s ≤ R}.Finite := by
  by_cases hne : J.Nonempty
  · obtain ⟨s₀, hmin⟩ := hJ.exists_isLeast hne
    refine (hpoint s₀ (hJI hmin.1)).subset ?_
    rintro j ⟨s, hs, hj⟩
    exact ((hmono j) (hJI hmin.1) (hJI hs) (hmin.2 hs)).trans hj
  · refine finite_empty.subset ?_
    rintro j ⟨s, hs, _⟩
    exact (hne ⟨s, hs⟩).elim

theorem finite_eqOn_compact_of_analytic {I J : Set ℝ} {f g : ℝ → ℝ}
    (hI : IsPreconnected I) (hJ : IsCompact J) (hJI : J ⊆ I)
    (hf : AnalyticOnNhd ℝ f I) (hg : AnalyticOnNhd ℝ g I)
    (hne : ∃ s ∈ I, f s ≠ g s) :
    {s | s ∈ J ∧ f s = g s}.Finite := by
  have hneI : {s | f s ≠ g s} ∈ Filter.codiscreteWithin I := by
    rcases hf.eqOn_or_eventually_ne_of_preconnected hg hI with heq | hneI
    · obtain ⟨s, hs, h⟩ := hne
      exact (h (heq hs)).elim
    · exact hneI
  have hfin := hJ.finite_sdiff_of_mem_codiscreteWithin (Filter.codiscreteWithin_mono hJI hneI)
  exact hfin.subset fun s hs => ⟨hs.1, fun h => h hs.2⟩

/-- Only finitely many shared parameter–energy pairs occur on the given rectangle. -/
theorem finite_comparison_on_rectangle {I J W : Set ℝ} {left right : ℝ → Set ℝ}
    (F : BranchFamily I left) (G : BranchFamily I right)
    (hI : IsPreconnected I) (hJ : IsCompact J) (hJI : J ⊆ I) (hW : BddAbove W)
    (hne : ∀ i j, ∃ s ∈ I, F.branch i s ≠ G.branch j s) :
    (comparisonSet I left right ∩ (J ×ˢ W)).Finite := by
  obtain ⟨R, hR⟩ := hW
  let L : Set ℕ := {i | ∃ s ∈ J, F.branch i s ≤ R}
  let R' : Set ℕ := {j | ∃ s ∈ J, G.branch j s ≤ R}
  have hL : L.Finite := F.finiteBelow R hJ hJI
  have hR' : R'.Finite := G.finiteBelow R hJ hJI
  let _ : Finite L := hL
  let _ : Finite R' := hR'
  let crossings (ij : L × R') : Set (ℝ × ℝ) :=
    (fun s => (s, F.branch ij.1 s)) '' {s | s ∈ J ∧ F.branch ij.1 s = G.branch ij.2 s}
  have hcross (ij : L × R') : (crossings ij).Finite :=
    (finite_eqOn_compact_of_analytic hI hJ hJI (F.analytic ij.1) (G.analytic ij.2)
      (hne ij.1 ij.2)).image _
  refine (finite_iUnion hcross).subset ?_
  rintro ⟨s, E⟩ ⟨⟨hsI, hleft, hright⟩, hsJ, hEW⟩
  obtain ⟨i, hi⟩ := F.covers hsI hleft
  obtain ⟨j, hj⟩ := G.covers hsI hright
  have hE : E ≤ R := hR hEW
  let ii : L := ⟨i, s, hsJ, hi.trans_le hE⟩
  let jj : R' := ⟨j, s, hsJ, hj.trans_le hE⟩
  exact mem_iUnion.2 ⟨(ii, jj), s, ⟨hsJ, hi.trans hj.symm⟩, Prod.ext rfl hi⟩

/-- Finiteness on compact rectangles gives a finite neighborhood around each admissible pair. -/
theorem locally_finite_of_finite_rectangles {I : Set ℝ} {S : Set (ℝ × ℝ)}
    (hI : IsOpen I)
    (hfin : ∀ ⦃J W : Set ℝ⦄, IsCompact J → J ⊆ I → IsCompact W →
      (S ∩ (J ×ˢ W)).Finite) :
    ∀ p : ℝ × ℝ, p.1 ∈ I → ∃ U ∈ 𝓝 p, (S ∩ U).Finite := by
  rintro ⟨s, E⟩ hs
  obtain ⟨J, hJn, hJI, hJ⟩ := local_compact_nhds (hI.mem_nhds hs)
  obtain ⟨W, hW, hWn⟩ := exists_compact_mem_nhds E
  exact ⟨J ×ˢ W, prod_mem_nhds hJn hWn, hfin hJ hJI hW⟩

/-- The parameter interval and energy line admit countable compact exhaustions. -/
theorem countable_of_finite_rectangles {I : Set ℝ} {S : Set (ℝ × ℝ)}
    (hI : IsOpen I) (hSI : S ⊆ I ×ˢ univ)
    (hfin : ∀ ⦃J W : Set ℝ⦄, IsCompact J → J ⊆ I → IsCompact W →
      (S ∩ (J ×ˢ W)).Finite) : S.Countable := by
  let _ : LocallyCompactSpace I := hI.locallyCompactSpace
  let J : ℕ → Set ℝ := fun n => Subtype.val '' compactCovering I n
  let piece (nm : ℕ × ℕ) := S ∩ (J nm.1 ×ˢ compactCovering ℝ nm.2)
  have hJ (n : ℕ) : J n ⊆ I := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have hp (nm : ℕ × ℕ) : (piece nm).Finite :=
    hfin ((isCompact_compactCovering I nm.1).image continuous_subtype_val)
      (hJ nm.1) (isCompact_compactCovering ℝ nm.2)
  refine (countable_iUnion fun nm => (hp nm).countable).mono ?_
  rintro ⟨s, E⟩ hs
  have hsI : s ∈ I := (hSI hs).1
  obtain ⟨n, hn⟩ := exists_mem_compactCovering (⟨s, hsI⟩ : I)
  obtain ⟨m, hm⟩ := exists_mem_compactCovering E
  exact mem_iUnion.2 ⟨(n, m), hs, ⟨⟨⟨s, hsI⟩, hn, rfl⟩, hm⟩⟩

theorem countable_comparison_projection {I : Set ℝ} {left right : ℝ → Set ℝ}
    (F : BranchFamily I left) (G : BranchFamily I right)
    (hI : IsOpen I) (hconn : IsPreconnected I)
    (hne : ∀ i j, ∃ s ∈ I, F.branch i s ≠ G.branch j s) :
    (Prod.fst '' comparisonSet I left right).Countable := by
  apply Set.Countable.image
  exact countable_of_finite_rectangles hI (fun _ h => ⟨h.1, trivial⟩)
    (fun {_ _} hJ hJI hW => finite_comparison_on_rectangle F G hconn hJ hJI hW.bddAbove hne)

theorem countable_flat_projection {Phase : Type*} {I : Set ℝ}
    (energy : Phase → ℝ → Set ℝ) (k₀ k₁ : Phase)
    (h : (Prod.fst '' comparisonSet I (energy k₀) (energy k₁)).Countable) :
    (Prod.fst '' flatPairs I energy).Countable :=
  h.mono (image_mono (flatPairs_subset_comparisonSet I energy k₀ k₁))

end FlatBands
