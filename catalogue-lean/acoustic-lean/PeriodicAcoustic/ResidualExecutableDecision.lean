import PeriodicAcoustic.ResidualExactDecision
import PeriodicAcoustic.RationalResidual

/-! Bounded least-section search for Class 576. Soundness and eventual
success are relative to an explicit exact decision procedure for the finite
ordered-ring sentences. The formula builders and search themselves are
executable. -/

open Set

namespace PeriodicAcoustic.ResidualSemialgebraic

def firstPassingSection (check : ℕ → Bool) (start : ℕ) : ℕ → Option ℕ
  | 0 => if check start then some start else none
  | fuel + 1 => if check start then some start else firstPassingSection check (start + 1) fuel

theorem firstPassingSection_spec (check : ℕ → Bool) (start fuel J : ℕ) :
    firstPassingSection check start fuel = some J ↔
      start ≤ J ∧ J ≤ start + fuel ∧ check J = true ∧
        ∀ i, start ≤ i → i < J → check i = false := by
  induction fuel generalizing start with
  | zero =>
    cases hs : check start
    · simp only [firstPassingSection, hs, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      constructor
      · intro h
        cases h
      · rintro ⟨h₁, h₂, hc, -⟩
        obtain rfl : start = J := Nat.le_antisymm h₁ h₂
        simp [hs] at hc
    · simp only [firstPassingSection, hs, ↓reduceIte, Option.some.injEq, Nat.add_zero]
      constructor
      · rintro rfl
        exact ⟨le_rfl, le_rfl, hs, fun i hi hlt => (Nat.not_lt_of_ge hi hlt).elim⟩
      · exact fun h => Nat.le_antisymm h.1 h.2.1
  | succ fuel ih =>
    cases hs : check start
    · simp only [firstPassingSection, hs, Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · rintro ⟨h₁, h₂, hc, hmin⟩
        refine ⟨by omega, by omega, hc, fun i hi hj => ?_⟩
        by_cases he : i = start
        · simpa only [he] using hs
        · exact hmin i (by omega) hj
      · rintro ⟨h₁, h₂, hc, hmin⟩
        have hn : start ≠ J := fun he => by simp [← he, hs] at hc
        exact ⟨by omega, by omega, hc, fun i hi hJ => hmin i (by omega) hJ⟩
    · simp only [firstPassingSection, hs, ↓reduceIte, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨le_rfl, by omega, hs, fun i hi hlt => (Nat.not_lt_of_ge hi hlt).elim⟩
      · rintro ⟨h₁, -, -, hmin⟩
        by_contra hn
        have hc := hmin start le_rfl (by omega)
        simp [hs] at hc

theorem firstPassingSection_isSome_iff (check : ℕ → Bool) (start fuel : ℕ) :
    (firstPassingSection check start fuel).isSome = true ↔
      ∃ J, start ≤ J ∧ J ≤ start + fuel ∧ check J = true := by
  induction fuel generalizing start with
  | zero =>
    cases hs : check start
    · simp only [firstPassingSection, hs, Bool.false_eq_true, ↓reduceIte, Option.isSome_none,
        false_iff, Nat.add_zero]
      rintro ⟨J, h₁, h₂, hc⟩
      obtain rfl : start = J := Nat.le_antisymm h₁ h₂
      simp [hs] at hc
    · simp only [firstPassingSection, hs, ↓reduceIte, Option.isSome_some, true_iff, Nat.add_zero]
      exact ⟨start, le_rfl, le_rfl, hs⟩
  | succ fuel ih =>
    cases hs : check start
    · simp only [firstPassingSection, hs, Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · rintro ⟨J, h₁, h₂, hc⟩
        exact ⟨J, by omega, by omega, hc⟩
      · rintro ⟨J, h₁, h₂, hc⟩
        have hn : start ≠ J := fun he => by simp [← he, hs] at hc
        exact ⟨J, by omega, by omega, hc⟩
    · simp only [firstPassingSection, hs, ↓reduceIte, Option.isSome_some, true_iff]
      exact ⟨start, le_rfl, by omega, hs⟩

variable {K : Type*} [CommRing K]

/-- The external input from effective real-closed-field quantifier elimination.
For algebraic coefficients the decision procedure uses their exact names. -/
structure ExactResidualDecider (μ : K →+* ℝ) where
  decideFormula : ∀ F Y, ResidualFormula K F Y → Bool
  correct : ∀ F Y (input : ResidualFormula K F Y),
    decideFormula F Y input = true ↔ input.TrueAt μ

/-- The data compiler includes all outgoing shifts and the observed target rows. -/
def executableResidualRows (S Y F : Finset Index) : Finset Index :=
  Y ∪ F.biUnion fun n => insert n ((S.image fun g => g + n) ∪ (S.image fun g => -g + n))

theorem executableResidualRows_eq (A : TrigTensor) (Y F : Finset Index) :
    executableResidualRows A.frequencies Y F = A.residualRows Y F := rfl

variable {μ : K →+* ℝ} (decider : ExactResidualDecider μ)
  (S : Finset Index) (cR cI : CoefficientTable K)

def executableOperatorSectionCheck (P J : ℕ) (η lo hi : K) : Bool :=
  let F := RationalTensor.cube J
  let Y := RationalTensor.cube P
  decider.decideFormula F Y
    (ResidualFormula.operatorWindow cR cI η lo hi (executableResidualRows S Y F))

def executableFrobeniusSectionCheck (P J : ℕ) (w lo hi : K) : Bool :=
  let F := RationalTensor.cube J
  let Y := RationalTensor.cube P
  decider.decideFormula F Y
    (ResidualFormula.frobeniusWindow cR cI w lo hi (executableResidualRows S Y F))

variable (A : TrigTensor)

theorem executableOperatorSectionCheck_correct (P J : ℕ) (η lo hi : K) :
    executableOperatorSectionCheck decider A.frequencies cR cI P J η lo hi = true ↔
      operatorWindowFormula (F := modeCube J) (Y := modeCube P) μ cR cI η lo hi
        (A.residualRows (modeCube P) (modeCube J)) := by
  simp only [executableOperatorSectionCheck, decider.correct, RationalTensor.cube_eq_modeCube,
    executableResidualRows_eq, holds_operatorWindowSentence]

theorem executableFrobeniusSectionCheck_correct (P J : ℕ) (w lo hi : K) :
    executableFrobeniusSectionCheck decider A.frequencies cR cI P J w lo hi = true ↔
      frobeniusWindowFormula (F := modeCube J) (Y := modeCube P) μ cR cI w lo hi
        (A.residualRows (modeCube P) (modeCube J)) := by
  simp only [executableFrobeniusSectionCheck, decider.correct, RationalTensor.cube_eq_modeCube,
    executableResidualRows_eq, holds_frobeniusWindowSentence]

def executableOperatorSectionSearch (P fuel : ℕ) (η lo hi : K) : Option ℕ :=
  firstPassingSection (fun J => executableOperatorSectionCheck decider S cR cI P J η lo hi) P fuel

def executableFrobeniusSectionSearch (P fuel : ℕ) (w lo hi : K) : Option ℕ :=
  firstPassingSection (fun J => executableFrobeniusSectionCheck decider S cR cI P J w lo hi) P fuel

variable
  (hR : ∀ g i j, μ (cR g i j) = (A.coefficient g i j).re)
  (hI : ∀ g i j, μ (cI g i j) = (A.coefficient g i j).im)

include hR hI in
/-- Any returned section excludes flatness on the entire physical window. -/
theorem noFlatOn_of_executableOperatorSectionCheck
    (a B : ℝ) (P J : ℕ) (η lo hi : K) (hη : 0 < μ η)
    (hmass : μ η = 1 - B / (a * ((P : ℝ) + 1 / 2) ^ 2)) (hcap : μ hi ≤ B)
    (ha : 0 < a) (hell : RealElliptic A.field a)
    (pass : executableOperatorSectionCheck decider A.frequencies cR cI P J η lo hi = true) :
    NoFlatOn A.field ((fun s : ℝ => 4 * Real.pi ^ 2 * s) '' Icc (μ lo) (μ hi)) := by
  rintro _ ⟨s, hs, rfl⟩
  have h := (executableOperatorSectionCheck_correct decider cR cI A P J η lo hi).mp pass
  have h' := (operatorWindowFormula_iff (F := modeCube J) μ A cR cI hR hI η lo hi hη _).mp h
  obtain ⟨q, uR, uI, hq, hpass⟩ := h' s hs
  rw [finiteResidualOperator_eq_finiteSectionResidual, hmass] at hpass
  exact ⟨physicalPhase q, A.omitted_of_finiteSectionResidual_opNorm_lt q s a B P (modeCube J)
    ha hell hq (hs.2.trans hcap) _ hpass⟩

include hR hI in
theorem noFlatOn_of_executableFrobeniusSectionCheck
    (a : ℝ) (P J : ℕ) (w lo hi : K) (hw : μ w = a * ((P : ℝ) + 1 / 2) ^ 2)
    (ha : 0 < a) (hell : RealElliptic A.field a)
    (pass : executableFrobeniusSectionCheck decider A.frequencies cR cI P J w lo hi = true) :
    NoFlatOn A.field ((fun s : ℝ => 4 * Real.pi ^ 2 * s) '' Icc (μ lo) (μ hi)) := by
  rintro _ ⟨s, hs, rfl⟩
  have h := (executableFrobeniusSectionCheck_correct decider cR cI A P J w lo hi).mp pass
  have h' := (frobeniusWindowFormula_iff (F := modeCube J) μ A cR cI hR hI a P w lo hi hw).mp h
  obtain ⟨q, U, hq, hpass⟩ := h' s hs
  exact ⟨physicalPhase q, A.omitted_of_residual q s a P (modeCube J) _ U ha hell hq (Finset.Subset.refl _) hpass⟩

include hR hI in
theorem noFlatOn_iff_executableOperatorSectionSearch_succeeds
    (a B : ℝ) (P : ℕ) (η lo hi : K) (hη : 0 < μ η)
    (hmass : μ η = 1 - B / (a * ((P : ℝ) + 1 / 2) ^ 2)) (hcap : μ hi ≤ B)
    (ha : 0 < a) (hell : RealElliptic A.field a) :
    NoFlatOn A.field ((fun s : ℝ => 4 * Real.pi ^ 2 * s) '' Icc (μ lo) (μ hi)) ↔
      ∃ fuel, (executableOperatorSectionSearch decider A.frequencies cR cI P fuel η lo hi).isSome = true := by
  constructor
  · intro homit
    obtain ⟨J, hPJ, hpass⟩ :=
      (noFlatOn_iff_exists_operatorWindowFormula μ A cR cI hR hI a B P η lo hi hη hmass hcap ha hell).mp homit
    refine ⟨J - P, (firstPassingSection_isSome_iff _ _ _).mpr ⟨J, hPJ, by omega, ?_⟩⟩
    exact (executableOperatorSectionCheck_correct decider cR cI A P J η lo hi).mpr (hpass J le_rfl)
  · rintro ⟨fuel, hfound⟩
    obtain ⟨J, _, _, hpass⟩ := (firstPassingSection_isSome_iff _ _ _).mp hfound
    exact noFlatOn_of_executableOperatorSectionCheck decider cR cI A hR hI a B P J η lo hi hη
      hmass hcap ha hell hpass

include hR hI in
theorem noFlatOn_iff_executableFrobeniusSectionSearch_succeeds
    (a : ℝ) (P : ℕ) (w lo hi : K) (hw : μ w = a * ((P : ℝ) + 1 / 2) ^ 2)
    (ha : 0 < a) (hell : RealElliptic A.field a)
    (hreserve : ∀ s ∈ Icc (μ lo) (μ hi), s < μ w) :
    NoFlatOn A.field ((fun s : ℝ => 4 * Real.pi ^ 2 * s) '' Icc (μ lo) (μ hi)) ↔
      ∃ fuel, (executableFrobeniusSectionSearch decider A.frequencies cR cI P fuel w lo hi).isSome = true := by
  constructor
  · intro homit
    obtain ⟨J, hPJ, hpass⟩ :=
      (noFlatOn_iff_exists_frobeniusWindowFormula μ A cR cI hR hI a P w lo hi hw ha hell hreserve).mp homit
    refine ⟨J - P, (firstPassingSection_isSome_iff _ _ _).mpr ⟨J, hPJ, by omega, ?_⟩⟩
    exact (executableFrobeniusSectionCheck_correct decider cR cI A P J w lo hi).mpr (hpass J le_rfl)
  · rintro ⟨fuel, hfound⟩
    obtain ⟨J, _, _, hpass⟩ := (firstPassingSection_isSome_iff _ _ _).mp hfound
    exact noFlatOn_of_executableFrobeniusSectionCheck decider cR cI A hR hI a P J w lo hi hw ha hell hpass

end PeriodicAcoustic.ResidualSemialgebraic
