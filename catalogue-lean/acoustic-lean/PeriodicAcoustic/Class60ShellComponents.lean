import PeriodicAcoustic.Class60AnisotropicShell

/-! A fixed finite hopping graph on any sufficiently high anisotropic
transverse shell has only collinear connected components. -/

noncomputable section

open scoped BigOperators

namespace PeriodicAcoustic.Class60

def shellSymShifts (S : Finset TransverseLattice) : Finset TransverseLattice :=
  S ∪ S.image Neg.neg

theorem shellSymShifts_neg_mem (S : Finset TransverseLattice) {q : TransverseLattice}
    (hq : q ∈ shellSymShifts S) : -q ∈ shellSymShifts S := by
  rw [shellSymShifts, Finset.mem_union] at hq ⊢
  rcases hq with hq | hq
  · exact Or.inr (Finset.mem_image_of_mem _ hq)
  · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
    exact Or.inl (by simpa only [neg_neg] using hr)

def anisotropicShellNeighbor (C : Fin 2 → Fin 2 → ℝ) (S : Finset TransverseLattice)
    (β : Fin 2 → ℝ) (e L : ℝ) (m n : TransverseLattice) : Prop :=
  anisotropicShell C β e L m ∧ anisotropicShell C β e L n ∧ n ≠ m ∧
    n - m ∈ shellSymShifts S

def anisotropicShellComponent (C : Fin 2 → Fin 2 → ℝ) (S : Finset TransverseLattice)
    (β : Fin 2 → ℝ) (e L : ℝ) : TransverseLattice → TransverseLattice → Prop :=
  Relation.ReflTransGen (anisotropicShellNeighbor C S β e L)

theorem anisotropicShellNeighbor_symm {C : Fin 2 → Fin 2 → ℝ} {S : Finset TransverseLattice}
    {β : Fin 2 → ℝ} {e L : ℝ} {m n : TransverseLattice}
    (h : anisotropicShellNeighbor C S β e L m n) :
    anisotropicShellNeighbor C S β e L n m := by
  refine ⟨h.2.1, h.1, h.2.2.1.symm, ?_⟩
  rw [← neg_sub]
  exact shellSymShifts_neg_mem S h.2.2.2

theorem anisotropicShellComponent_symm {C : Fin 2 → Fin 2 → ℝ} {S : Finset TransverseLattice}
    {β : Fin 2 → ℝ} {e L : ℝ} {m n : TransverseLattice}
    (h : anisotropicShellComponent C S β e L m n) :
    anisotropicShellComponent C S β e L n m := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hEdge hInv => exact hInv.head (anisotropicShellNeighbor_symm hEdge)

/-- A phase-uniform cutoff obtained by summing the upper bounds from
all independent pairs of possible incident shifts. -/
def anisotropicShellCutoff (C : Fin 2 → Fin 2 → ℝ) (S : Finset TransverseLattice) (L : ℝ) : ℝ :=
  1 + L + ∑ q ∈ shellSymShifts S, ∑ r ∈ shellSymShifts S, anisotropicTwoStripEnergyCap C L q r

theorem anisotropicShell_incident_hops_parallel (C : Fin 2 → Fin 2 → ℝ)
    (hC : ∀ i j, C i j = C j i)
    (hpos : ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < transverseBilinear C x x)
    (S : Finset TransverseLattice) (β : Fin 2 → ℝ) {e L : ℝ}
    (he : anisotropicShellCutoff C S L ≤ e) {m n p : TransverseLattice}
    (hn : anisotropicShellNeighbor C S β e L m n)
    (hp : anisotropicShellNeighbor C S β e L m p) :
    transverseDet (n - m) (p - m) = 0 := by
  by_contra hdet
  have hn' : anisotropicShell C β e L (m + (n - m)) := by
    rw [show m + (n - m) = n by abel]
    exact hn.2.1
  have hp' : anisotropicShell C β e L (m + (p - m)) := by
    rw [show m + (p - m) = p by abel]
    exact hp.2.1
  have hbound := anisotropicShell_energy_le_of_independent_hops C hC hpos β hdet hn.1 hn' hp'
  have hpair := Finset.single_le_sum (fun g _ => anisotropicTwoStripEnergyCap_nonneg C L (n - m) g)
    hp.2.2.2
  have hall :
      (∑ r ∈ shellSymShifts S, anisotropicTwoStripEnergyCap C L (n - m) r) ≤
        ∑ q ∈ shellSymShifts S, ∑ r ∈ shellSymShifts S, anisotropicTwoStripEnergyCap C L q r :=
    Finset.single_le_sum (fun q _ => Finset.sum_nonneg fun r _ =>
      anisotropicTwoStripEnergyCap_nonneg C L q r) hn.2.2.2
  have hlow : e - L ≤ stationaryTransverseEnergy C β m := by
    have hh := (abs_le.mp hn.1).1
    linarith
  unfold anisotropicShellCutoff at he
  linarith only [hbound, hpair.trans hall, hlow, he]

private theorem transverseDet_trans {q r s : TransverseLattice} (hr : r ≠ 0)
    (hqr : transverseDet q r = 0) (hrs : transverseDet r s = 0) :
    transverseDet q s = 0 := by
  have h (i : Fin 2) : r i * transverseDet q s = q i * transverseDet r s + s i * transverseDet q r := by
    fin_cases i
    · change r 0 * transverseDet q s = q 0 * transverseDet r s + s 0 * transverseDet q r
      unfold transverseDet
      ring
    · change r 1 * transverseDet q s = q 1 * transverseDet r s + s 1 * transverseDet q r
      unfold transverseDet
      ring
  have hne : ∃ i : Fin 2, r i ≠ 0 := by
    by_contra! hz
    exact hr (funext hz)
  obtain ⟨i, hi⟩ := hne
  have hz := h i
  rw [hqr, hrs, mul_zero, mul_zero, add_zero] at hz
  exact (mul_eq_zero.mp hz).resolve_left hi

private theorem transverseDet_add_displacements (q m n p : TransverseLattice) :
    transverseDet q (p - m) = transverseDet q (n - m) + transverseDet q (p - n) := by
  simp only [transverseDet, Pi.sub_apply]
  ring

private theorem transverseDet_of_reverse {q r s : TransverseLattice}
    (h : transverseDet (q - r) s = 0) : transverseDet (r - q) s = 0 := by
  simp only [transverseDet, Pi.sub_apply] at h ⊢
  linear_combination -h

private theorem anisotropicShell_component_line_invariant (C : Fin 2 → Fin 2 → ℝ)
    (hC : ∀ i j, C i j = C j i)
    (hpos : ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < transverseBilinear C x x)
    (S : Finset TransverseLattice) (β : Fin 2 → ℝ) {e L : ℝ}
    (he : anisotropicShellCutoff C S L ≤ e) {m m' n : TransverseLattice}
    (hstart : anisotropicShellNeighbor C S β e L m m')
    (hpath : anisotropicShellComponent C S β e L m n) :
    transverseDet (m' - m) (n - m) = 0 ∧
      ∀ p, anisotropicShellNeighbor C S β e L n p → transverseDet (m' - m) (p - n) = 0 := by
  induction hpath with
  | refl =>
    exact ⟨by simp [transverseDet], fun p h => anisotropicShell_incident_hops_parallel C hC hpos S β
      he hstart h⟩
  | @tail n p _ hEdge hInv =>
    have h₁ := hInv.2 p hEdge
    refine ⟨?_, ?_⟩
    · rw [transverseDet_add_displacements (m' - m) m n p, hInv.1, h₁, add_zero]
    · intro q hq
      have h₂ := anisotropicShell_incident_hops_parallel C hC hpos S β he
        (anisotropicShellNeighbor_symm hEdge) hq
      exact transverseDet_trans (sub_ne_zero.mpr hEdge.2.2.1) h₁ (transverseDet_of_reverse h₂)

/-- Every component is a singleton or lies on a line parallel to a
nonzero material shift, uniformly for every real transverse phase. -/
theorem anisotropicShell_components_singleton_or_collinear (C : Fin 2 → Fin 2 → ℝ)
    (hC : ∀ i j, C i j = C j i)
    (hpos : ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < transverseBilinear C x x)
    (S : Finset TransverseLattice) (β : Fin 2 → ℝ) {e L : ℝ}
    (he : anisotropicShellCutoff C S L ≤ e) (m : TransverseLattice) :
    (∀ n, anisotropicShellComponent C S β e L m n → n = m) ∨
      ∃ q ∈ shellSymShifts S, q ≠ 0 ∧ ∀ n p,
        anisotropicShellComponent C S β e L m n → anisotropicShellComponent C S β e L m p →
          transverseDet q (p - n) = 0 := by
  by_cases h : ∃ n, anisotropicShellNeighbor C S β e L m n
  · obtain ⟨m', hm'⟩ := h
    refine Or.inr ⟨m' - m, hm'.2.2.2, sub_ne_zero.mpr hm'.2.2.1, ?_⟩
    intro n p hn hp
    have hi := (anisotropicShell_component_line_invariant C hC hpos S β he hm' hn).1
    have hj := (anisotropicShell_component_line_invariant C hC hpos S β he hm' hp).1
    rwa [transverseDet_add_displacements (m' - m) m n p, hi, zero_add] at hj
  · left
    intro n hn
    rcases hn.cases_head with hnm | ⟨p, hp, _⟩
    · exact hnm.symm
    · exact (h ⟨p, hp⟩).elim

end PeriodicAcoustic.Class60
