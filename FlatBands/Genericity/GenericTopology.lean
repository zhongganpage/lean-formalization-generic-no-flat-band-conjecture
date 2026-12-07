import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.GDelta.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-! The topological deductions for a family of real fibre spectra. -/

open Set

namespace FlatBands.GenericTopology

variable {X K : Type*} [TopologicalSpace X]

/-- An energy belongs to every phase of the coefficient `x`. -/
def HasFlatEnergy (energy : X → K → ℝ → Prop) (x : X) : Prop :=
  ∃ E, ∀ k, energy x k E

/-- Closed fibre graphs imply closedness of the tensors admitting a flat energy
in a compact energy window. -/
theorem isClosed_flat_in_window (energy : X → K → ℝ → Prop)
    (graphs : ∀ k, IsClosed {p : X × ℝ | energy p.1 k p.2})
    {W : Set ℝ} (hW : IsCompact W) :
    IsClosed {x | ∃ E ∈ W, ∀ k, energy x k E} := by
  let _ : CompactSpace W := isCompact_iff_compactSpace.mp hW
  let j : X × W → X × ℝ := fun p => (p.1, p.2.val)
  have hj : Continuous j :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  let S : Set (X × W) := ⋂ k, j ⁻¹' {p | energy p.1 k p.2}
  have hS : IsClosed S := isClosed_iInter (fun k => (graphs k).preimage hj)
  have heq : {x | ∃ E ∈ W, ∀ k, energy x k E} = Prod.fst '' S := by
    ext x
    constructor
    · rintro ⟨E, hE, hk⟩
      exact ⟨(x, ⟨E, hE⟩), mem_iInter.mpr hk, rfl⟩
    · rintro ⟨⟨y, E⟩, h, rfl⟩
      refine ⟨E.val, E.property, ?_⟩
      intro k
      change (y, E) ∈ j ⁻¹' {p | energy p.1 k p.2}
      exact mem_iInter.mp h k
  rw [heq]
  exact isClosedMap_fst_of_compactSpace S hS

/-- The exact no-flat locus is a countable intersection of open sets. -/
theorem isGδ_no_flat (energy : X → K → ℝ → Prop)
    (graphs : ∀ k, IsClosed {p : X × ℝ | energy p.1 k p.2}) :
    IsGδ {x | ¬ HasFlatEnergy energy x} := by
  let bad (n : ℕ) : Set X :=
    {x | ∃ E ∈ Icc (-(n : ℝ)) (n : ℝ), ∀ k, energy x k E}
  have closed_bad (n : ℕ) : IsClosed (bad n) :=
    isClosed_flat_in_window energy graphs isCompact_Icc
  have heq : {x | ¬ HasFlatEnergy energy x} = ⋂ n : ℕ, (bad n)ᶜ := by
    ext x
    constructor
    · intro hx
      apply mem_iInter.mpr
      intro n
      rintro ⟨E, _, hk⟩
      exact hx ⟨E, hk⟩
    · intro hx
      rintro ⟨E, hk⟩
      obtain ⟨n, hn⟩ := exists_nat_ge |E|
      have hleft : -(n : ℝ) ≤ E := by linarith [neg_abs_le E]
      have hright : E ≤ (n : ℝ) := (le_abs_self E).trans hn
      exact (mem_iInter.mp hx n) ⟨E, ⟨hleft, hright⟩, hk⟩
  rw [heq]
  exact IsGδ.iInter_of_isOpen (fun n => (closed_bad n).isOpen_compl)

/-- It is enough to have a dense set of starting tensors for lines with
countably many bad parameters in some right neighborhood of zero. -/
theorem dense_no_flat_of_dense_lines (energy : X → K → ℝ → Prop)
    {S : Set X} (hS : Dense S)
    (lines : ∀ x ∈ S, ∃ (line : ℝ → X) (r : ℝ), line 0 = x ∧
      ContinuousAt line 0 ∧ 0 < r ∧
      {s : ℝ | s ∈ Ioo 0 r ∧ HasFlatEnergy energy (line s)}.Countable) :
    Dense {x | ¬ HasFlatEnergy energy x} := by
  rw [dense_iff_inter_open]
  intro U hU hne
  obtain ⟨x, hxs, hx⟩ := hS.exists_mem_open hU hne
  obtain ⟨line, r, hzero, hline, hr, hcount⟩ := lines x hxs
  have hx' : line 0 ∈ U := hzero.symm ▸ hx
  have hnb : line ⁻¹' U ∈ nhds (0 : ℝ) := hline (hU.mem_nhds hx')
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hnb
  have hpos : 0 < min r δ := lt_min hr hδ
  obtain ⟨s, hout, hs⟩ :=
    (hcount.dense_compl ℝ).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hpos)
  have hsδ : s < δ := hs.2.trans_le (min_le_right _ _)
  have hsr : s < r := hs.2.trans_le (min_le_left _ _)
  have hball : s ∈ Metric.ball (0 : ℝ) δ := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hs.1] using hsδ
  exact ⟨line s, hsub hball, fun he => hout ⟨⟨hs.1, hsr⟩, he⟩⟩

/-- A specialization when there is an admissible line from every tensor. -/
theorem dense_no_flat (energy : X → K → ℝ → Prop)
    (lines : ∀ x : X, ∃ (line : ℝ → X) (r : ℝ), line 0 = x ∧
      ContinuousAt line 0 ∧ 0 < r ∧
      {s : ℝ | s ∈ Ioo 0 r ∧ HasFlatEnergy energy (line s)}.Countable) :
    Dense {x | ¬ HasFlatEnergy energy x} :=
  dense_no_flat_of_dense_lines energy dense_univ (fun x _ => lines x)

end FlatBands.GenericTopology
