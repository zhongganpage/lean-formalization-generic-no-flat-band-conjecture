import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith

/-! Variational trial counts. These compare dimensions of admissible
trial spaces directly, without ordering physical eigenvectors. -/

noncomputable section

open Module Set

namespace PeriodicAcoustic.Class41

variable {X : Type*} [AddCommGroup X] [Module ℂ X]

/-- Dimensions of finite trial spaces whose nonzero vectors obey the
specified condition. -/
def trialDimensions (P : X → Prop) : Set ℕ :=
  {d | ∃ U : Submodule ℂ X, FiniteDimensional ℂ U ∧
    (∀ x ∈ U, x ≠ 0 → P x) ∧ finrank ℂ U = d}

theorem trialDimensions_nonempty (P : X → Prop) : (trialDimensions P).Nonempty := by
  refine ⟨0,⊥,inferInstance,?_,finrank_bot _ _⟩
  intro x hx hn
  exact (hn (by simpa using hx)).elim

/-- The largest admissible trial dimension when the set of such
dimensions is bounded. -/
def trialCount (P : X → Prop) : ℕ := sSup (trialDimensions P)

theorem trialCount_attained (P : X → Prop) (hP : BddAbove (trialDimensions P)) :
    ∃ U : Submodule ℂ X, FiniteDimensional ℂ U ∧
      (∀ x ∈ U, x ≠ 0 → P x) ∧ finrank ℂ U = trialCount P :=
  Nat.sSup_mem (trialDimensions_nonempty P) hP

theorem finrank_le_trialCount (P : X → Prop) (hP : BddAbove (trialDimensions P))
    (U : Submodule ℂ X) [FiniteDimensional ℂ U] (hU : ∀ x ∈ U, x ≠ 0 → P x) :
    finrank ℂ U ≤ trialCount P :=
  le_csSup hP ⟨U,inferInstance,hU,rfl⟩

theorem trialCount_le_of_forall_finrank_le (P : X → Prop) {d : ℕ}
    (h : ∀ U : Submodule ℂ X, FiniteDimensional ℂ U → (∀ x ∈ U, x ≠ 0 → P x) → finrank ℂ U ≤ d) :
    trialCount P ≤ d := by
  apply csSup_le (trialDimensions_nonempty P)
  rintro _ ⟨U,hFin,hU,rfl⟩
  exact h U hFin hU

theorem trialCount_mono {P Q : X → Prop} (hQ : BddAbove (trialDimensions Q))
    (hPQ : ∀ x, x ≠ 0 → P x → Q x) : trialCount P ≤ trialCount Q := by
  apply trialCount_le_of_forall_finrank_le
  intro U hFin hU
  have : FiniteDimensional ℂ U := hFin
  exact finrank_le_trialCount Q hQ U (fun x hx hn => hPQ x hn (hU x hx hn))

def closedTrialCount (Q mass : X → ℝ) (E : ℝ) : ℕ :=
  trialCount (fun u => Q u ≤ E*mass u)

def strictTrialCount (Q mass : X → ℝ) (E : ℝ) : ℕ :=
  trialCount (fun u => Q u < E*mass u)

/-- An upward form shift exceeding the window length carries every
upper trial at the larger parameter into a strict lower trial at the
smaller parameter. -/
theorem closedTrialCount_le_strictTrialCount_of_rise
    (Q₁ Q₂ mass : X → ℝ) {lo hi rise : ℝ}
    (hMass : ∀ u, u ≠ 0 → 0 < mass u) (hGap : hi-lo < rise)
    (hRise : ∀ u, Q₁ u+rise*mass u ≤ Q₂ u)
    (hBound : BddAbove (trialDimensions (fun u => Q₁ u < lo*mass u))) :
    closedTrialCount Q₂ mass hi ≤ strictTrialCount Q₁ mass lo := by
  apply trialCount_mono hBound
  intro u hu h
  have hmul := mul_lt_mul_of_pos_right hGap (hMass u hu)
  linarith only [h,hRise u,hmul]

/-- Moving either form by a controlled mass term moves the variational
closed cutoff by that term, with full multiplicity. -/
theorem closedTrialCount_le_of_shift
    (Q₁ Q₂ mass : X → ℝ) (E shift : ℝ)
    (hShift : ∀ u, Q₂ u ≤ Q₁ u+shift*mass u)
    (hBound : BddAbove (trialDimensions (fun u => Q₂ u ≤ (E+shift)*mass u))) :
    closedTrialCount Q₁ mass E ≤ closedTrialCount Q₂ mass (E+shift) := by
  apply trialCount_mono hBound
  intro u _ h
  rw [add_mul]
  exact (hShift u).trans (add_le_add h le_rfl)

theorem strictTrialCount_le_of_shift
    (Q₁ Q₂ mass : X → ℝ) (E shift : ℝ)
    (hShift : ∀ u, Q₂ u ≤ Q₁ u+shift*mass u)
    (hBound : BddAbove (trialDimensions (fun u => Q₂ u < (E+shift)*mass u))) :
    strictTrialCount Q₁ mass E ≤ strictTrialCount Q₂ mass (E+shift) := by
  apply trialCount_mono hBound
  intro u _ h
  rw [add_mul]
  exact (hShift u).trans_lt (add_lt_add_of_lt_of_le h le_rfl)

/-- A true weak eigenvector creates a gap between the strict lower
trial count and the closed upper trial count. The residual form at
its own eigenvalue is unchanged by adding its multiples. -/
theorem strictTrialCount_lt_closedTrialCount_of_eigenline
    (Q mass : X → ℝ) (hQ₀ : Q 0 = 0) (hM₀ : mass 0 = 0)
    {lo hi eigenvalue : ℝ} (hlo : lo ≤ eigenvalue) (hhi : eigenvalue ≤ hi)
    (hMass : ∀ u, 0 ≤ mass u)
    {v : X} (hv : v ≠ 0)
    (hEigen : ∀ (u : X) (c : ℂ),
      Q (u+c • v)-eigenvalue*mass (u+c • v) = Q u-eigenvalue*mass u)
    (hLow : BddAbove (trialDimensions (fun u => Q u < lo*mass u)))
    (hHigh : BddAbove (trialDimensions (fun u => Q u ≤ hi*mass u))) :
    strictTrialCount Q mass lo < closedTrialCount Q mass hi := by
  obtain ⟨U,hFin,hU,hDim⟩ := trialCount_attained (fun u => Q u < lo*mass u) hLow
  have : FiniteDimensional ℂ U := hFin
  let V := Submodule.span ℂ {v}
  have hV (x : X) (hx : x ∈ V) : Q x = eigenvalue*mass x := by
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
    have h := hEigen 0 c
    simpa only [zero_add,hQ₀,hM₀,mul_zero,sub_zero,sub_eq_zero] using h
  have hDisjoint : Disjoint U V := by
    rw [Submodule.disjoint_def]
    intro x hx hVx
    by_contra hn
    have hlt := hU x hx hn
    rw [hV x hVx] at hlt
    exact hlt.not_ge (mul_le_mul_of_nonneg_right hlo (hMass x))
  have hSup (x : X) (hx : x ∈ U ⊔ V) (_ : x ≠ 0) : Q x ≤ hi*mass x := by
    obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
    have hres := hEigen u c
    have huQ : Q u ≤ eigenvalue*mass u := by
      by_cases hun : u = 0
      · rw [hun,hQ₀,hM₀,mul_zero]
      · exact (hU u hu hun).le.trans (mul_le_mul_of_nonneg_right hlo (hMass u))
    exact (show Q (u+c • v) ≤ eigenvalue*mass (u+c • v) by linarith only [hres,huQ]).trans
      (mul_le_mul_of_nonneg_right hhi (hMass _))
  have hDimV : finrank ℂ V = 1 := finrank_span_singleton hv
  have hDimJoin := Submodule.finrank_sup_add_finrank_inf_eq U V
  rw [hDisjoint.eq_bot,finrank_bot,add_zero,hDim,hDimV] at hDimJoin
  have hcount := finrank_le_trialCount (fun u => Q u ≤ hi*mass u) hHigh (U ⊔ V) hSup
  unfold strictTrialCount closedTrialCount
  omega

end PeriodicAcoustic.Class41
