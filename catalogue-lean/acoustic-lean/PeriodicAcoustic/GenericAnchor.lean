import PeriodicAcoustic.ConstantTensor
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.Compactness.Lindelof

/-! Separation of two entire fibre spectra at a constant tensor and the
countable collision argument for a family with global analytic eigenvalue lists. -/

noncomputable section

open Set Filter

namespace PeriodicAcoustic

/-- The two specified fibres have no common weak eigenvalue. -/
def SeparatedFibres (A : Field) (k₀ k₁ : Phase) : Prop :=
  ∀ E, ¬ (Present A k₀ E ∧ Present A k₁ E)

theorem SeparatedFibres.noFlatOn {A : Field} {k₀ k₁ : Phase} (h : SeparatedFibres A k₀ k₁) :
    NoFlatOn A univ := by
  intro E _
  by_cases hp : Present A k₀ E
  · exact ⟨k₁, fun hq => h E ⟨hp, hq⟩⟩
  · exact ⟨k₀, hp⟩

def scalarAnchorMatrix (c : ℝ) (i j : Fin 3) : ℝ := if i = j then c else 0

def scalarAnchor (c : ℝ) : TrigTensor :=
  constantTensor (scalarAnchorMatrix c) (fun i j => by simp [scalarAnchorMatrix, eq_comm])

/-- A sign change in the first lattice direction. -/
def anchorPhase : Phase := Function.update 0 0 Real.pi

private def periodicShell (n : Index) : ℤ := n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2
private def antiperiodicShell (n : Index) : ℤ := periodicShell n + n 0

private theorem scalar_mode_zero (c : ℝ) (n : Index) :
    constantModeEnergy (scalarAnchorMatrix c) 0 n =
      c * Real.pi ^ 2 * ((4 * periodicShell n : ℤ) : ℝ) := by
  simp [constantModeEnergy, scalarAnchorMatrix, Fin.sum_univ_three, momentum, periodicShell]
  ring

private theorem scalar_mode_pi (c : ℝ) (n : Index) :
    constantModeEnergy (scalarAnchorMatrix c) anchorPhase n =
      c * Real.pi ^ 2 * ((4 * antiperiodicShell n + 1 : ℤ) : ℝ) := by
  simp [constantModeEnergy, scalarAnchorMatrix, Fin.sum_univ_three, momentum, periodicShell,
    antiperiodicShell, anchorPhase]
  ring

/-- For the nonzero scalar constant tensor, the two normalized spectra are respectively
0 and 1 modulo 4 in units of cπ². -/
theorem scalarAnchor_separated (c : ℝ) (hc : c ≠ 0) :
    SeparatedFibres (scalarAnchor c).field 0 anchorPhase := by
  rintro E ⟨h₀, hπ⟩
  obtain ⟨n, hn⟩ := (constantTensor_present_iff _ _ _ _).mp h₀
  obtain ⟨m, hm⟩ := (constantTensor_present_iff _ _ _ _).mp hπ
  rw [scalar_mode_zero] at hn
  rw [scalar_mode_pi] at hm
  have h := mul_left_cancel₀ (mul_ne_zero hc (pow_ne_zero 2 Real.pi_ne_zero)) (hn.trans hm.symm)
  have hi : 4 * periodicShell n = 4 * antiperiodicShell m + 1 := by exact_mod_cast h
  omega

/-- At any constant anisotropic background B with B₀₀>0, fix one entire spectrum.
On every axial phase line at most countably many second fibres intersect that spectrum. -/
theorem constantTensor_collisionPhases_countable (B : Fin 3 → Fin 3 → ℝ) (hB : ∀ i j, B i j = B j i)
    (hpos : 0 < B 0 0) (k₀ q : Phase) :
    {t : ℝ | ¬ SeparatedFibres (constantTensor B hB).field k₀ (Function.update q 0 t)}.Countable := by
  apply (countable_iUnion (fun n : Index => constantTensor_slice_countable B hB hpos q
    (constantModeEnergy B k₀ n))).mono
  intro t ht
  by_contra hn
  apply ht
  rintro E ⟨h₀, ht'⟩
  obtain ⟨n, rfl⟩ := (constantTensor_present_iff _ _ _ _).mp h₀
  exact hn (mem_iUnion.mpr ⟨n, ht'⟩)

theorem constantTensor_exists_separated (B : Fin 3 → Fin 3 → ℝ) (hB : ∀ i j, B i j = B j i)
    (hpos : 0 < B 0 0) (k₀ q : Phase) (V : Set ℝ) (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ t ∈ V, SeparatedFibres (constantTensor B hB).field k₀ (Function.update q 0 t) := by
  obtain ⟨t, ht, hg⟩ := dense_iff_inter_open.mp
    ((constantTensor_collisionPhases_countable B hB hpos k₀ q).dense_compl ℝ) V hV hne
  exact ⟨t, ht, not_not.mp hg⟩

/-- An analytic parametrization of the entire weak spectrum on a real parameter set.
Branches may repeat or cross. -/
structure AnalyticFibreList (A : ℝ → Field) (I : Set ℝ) (k : Phase) where
  branch : ℕ → ℝ → ℝ
  analytic : ∀ i, AnalyticOnNhd ℝ (branch i) I
  enumerates : ∀ t ∈ I, ∀ E, Present (A t) k E ↔ ∃ i, branch i t = E

private theorem countable_branch_equalities {I : Set ℝ} (hI : IsPreconnected I)
    {f g : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f I) (hg : AnalyticOnNhd ℝ g I)
    {t₀ : ℝ} (ht : t₀ ∈ I) (hneq : f t₀ ≠ g t₀) :
    ({t | f t = g t} ∩ I).Countable := by
  have hd := (hf.eqOn_or_eventually_ne_of_preconnected hg hI).resolve_left (fun h => hneq (h ht))
  exact IsLindelof.of_coe.countable_of_isDiscrete (isDiscrete_of_codiscreteWithin hd)

/-- The exceptional set is countable when each pair of analytic branches is
separated somewhere on the connected parameter set. -/
theorem collisionParameters_countable_of_pairwise {A : ℝ → Field} {I : Set ℝ} (hI : IsPreconnected I)
    {k₀ k₁ : Phase} (L : AnalyticFibreList A I k₀) (R : AnalyticFibreList A I k₁)
    (hsep : ∀ i j, ∃ t ∈ I, L.branch i t ≠ R.branch j t) :
    {t ∈ I | ¬ SeparatedFibres (A t) k₀ k₁}.Countable := by
  have hne (i j : ℕ) : ({t | L.branch i t = R.branch j t} ∩ I).Countable := by
    obtain ⟨t, ht, hne⟩ := hsep i j
    exact countable_branch_equalities hI (L.analytic i) (R.analytic j) ht hne
  apply (countable_iUnion (fun i => countable_iUnion (fun j =>
    hne i j))).mono
  rintro t ⟨htI, hcollision⟩
  by_contra hn
  apply hcollision
  rintro E ⟨h₀, h₁⟩
  obtain ⟨i, hi⟩ := (L.enumerates _ htI _).mp h₀
  obtain ⟨j, hj⟩ := (R.enumerates _ htI _).mp h₁
  exact hn (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, hi.trans hj.symm, htI⟩⟩)

/-- A single parameter with disjoint fibre spectra suffices to separate
every analytic branch pair. -/
theorem collisionParameters_countable {A : ℝ → Field} {I : Set ℝ} (hI : IsPreconnected I)
    {k₀ k₁ : Phase} (L : AnalyticFibreList A I k₀) (R : AnalyticFibreList A I k₁)
    {t₀ : ℝ} (ht : t₀ ∈ I) (hsep : SeparatedFibres (A t₀) k₀ k₁) :
    {t ∈ I | ¬ SeparatedFibres (A t) k₀ k₁}.Countable := by
  apply collisionParameters_countable_of_pairwise hI L R
  intro i j
  refine ⟨t₀, ht, fun h => ?_⟩
  exact hsep _ ⟨(L.enumerates _ ht _).mpr ⟨i, h⟩, (R.enumerates _ ht _).mpr ⟨j, rfl⟩⟩

theorem flatParameters_countable {A : ℝ → Field} {I : Set ℝ} (hI : IsPreconnected I)
    {k₀ k₁ : Phase} (L : AnalyticFibreList A I k₀) (R : AnalyticFibreList A I k₁)
    {t₀ : ℝ} (ht : t₀ ∈ I) (hsep : SeparatedFibres (A t₀) k₀ k₁) :
    {t ∈ I | ∃ E, Flat (A t) E}.Countable := by
  apply (collisionParameters_countable hI L R ht hsep).mono
  rintro t ⟨htI, E, he⟩
  exact ⟨htI, fun h => h E ⟨he k₀, he k₁⟩⟩

end PeriodicAcoustic
