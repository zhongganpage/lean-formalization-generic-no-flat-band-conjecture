import PeriodicAcoustic.ResidualOperatorWindow
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Encodable.Basic

/-! Finite ordered-ring syntax for the two exact Class 576 window checks.
The syntax has no dependence on real or complex arithmetic. Each block binder
binds only its indicated finite list of coordinates. -/

open Set MvPolynomial
open scoped BigOperators

namespace PeriodicAcoustic.ResidualSemialgebraic

inductive RingTerm (K V : Type*) where
  | const : K → RingTerm K V
  | var : V → RingTerm K V
  | add : RingTerm K V → RingTerm K V → RingTerm K V
  | sub : RingTerm K V → RingTerm K V → RingTerm K V
  | mul : RingTerm K V → RingTerm K V → RingTerm K V

namespace RingTerm

variable {K V : Type*}

noncomputable def polynomial [CommRing K] : RingTerm K V → MvPolynomial V K
  | .const k => C k
  | .var v => X v
  | .add t u => t.polynomial + u.polynomial
  | .sub t u => t.polynomial - u.polynomial
  | .mul t u => t.polynomial * u.polynomial

def square (t : RingTerm K V) : RingTerm K V := .mul t t

@[simp] theorem polynomial_square [CommRing K] (t : RingTerm K V) :
    t.square.polynomial = t.polynomial ^ 2 := by
  rw [square, polynomial, pow_two]

def sumList {ι : Type*} [Zero K] : List ι → (ι → RingTerm K V) → RingTerm K V
  | [], _ => .const 0
  | x :: l, f => .add (f x) (sumList l f)

theorem polynomial_sumList {ι : Type*} [CommRing K] (l : List ι) (f : ι → RingTerm K V) :
    (sumList l f).polynomial = (l.map fun i => (f i).polynomial).sum := by
  induction l with
  | nil => simp [sumList, polynomial]
  | cons x l ih => simp [sumList, polynomial, ih]

end RingTerm

private def modeCode (m : Index) : ℕ := Encodable.encode (m 0, m 1, m 2)

private theorem modeCode_injective : Function.Injective modeCode := by
  intro m n h
  have ht := Encodable.encode_injective h
  funext i
  fin_cases i
  · exact congrArg Prod.fst ht
  · exact congrArg (fun t : ℤ × ℤ × ℤ => t.2.1) ht
  · exact congrArg (fun t : ℤ × ℤ × ℤ => t.2.2) ht

private def modeCodeLE {I : Type*} (indices : I ↪ Index) (x y : I) : Prop :=
  modeCode (indices x) ≤ modeCode (indices y)

private instance {I : Type*} (indices : I ↪ Index) : DecidableRel (modeCodeLE indices) :=
  fun x y => inferInstanceAs (Decidable (modeCode (indices x) ≤ modeCode (indices y)))

private instance {I : Type*} (indices : I ↪ Index) : IsTrans I (modeCodeLE indices) where
  trans _ _ _ := Nat.le_trans

private instance {I : Type*} (indices : I ↪ Index) : Std.Antisymm (modeCodeLE indices) where
  antisymm _ _ h₁ h₂ := indices.injective (modeCode_injective (Nat.le_antisymm h₁ h₂))

private instance {I : Type*} (indices : I ↪ Index) : Std.Total (modeCodeLE indices) where
  total x y := Nat.le_total (modeCode (indices x)) (modeCode (indices y))

/-- A computable enumeration of all residual rows. -/
def orderedRows (T : Finset Index) : List Index :=
  T.sort (modeCodeLE (Function.Embedding.refl Index))

/-- A computable enumeration of the trace or trial coordinates. -/
def orderedModes (S : Finset Index) : List S := S.attach.sort (modeCodeLE (Function.Embedding.subtype _))

theorem orderedRows_sum {M : Type*} [AddCommMonoid M] (T : Finset Index) (f : Index → M) :
    ((orderedRows T).map f).sum = ∑ i ∈ T, f i := by
  unfold orderedRows
  rw [((Finset.sort_perm_toList _ _).map f).sum_eq, Finset.sum_map_toList]

theorem orderedModes_sum {M : Type*} [AddCommMonoid M] (S : Finset Index) (f : S → M) :
    ((orderedModes S).map f).sum = ∑ i, f i := by
  unfold orderedModes
  rw [((Finset.sort_perm_toList _ _).map f).sum_eq, Finset.sum_map_toList, Finset.attach_eq_univ]

theorem finRange3_sum {M : Type*} [AddCommMonoid M] (f : Fin 3 → M) :
    ((List.finRange 3).map f).sum = ∑ i, f i := by
  rw [← List.sum_toFinset f (List.nodup_finRange 3)]
  congr 1

variable {K : Type*} {F Y : Finset Index} [CommRing K]

abbrev ResidualTerm (K : Type*) (F Y : Finset Index) := RingTerm K (Variable F Y)

namespace ResidualTerm

def entry (c : CoefficientTable K) (m n : Index) : ResidualTerm K F Y :=
  RingTerm.sumList (List.finRange 3) fun i =>
    RingTerm.sumList (List.finRange 3) fun j =>
      .mul (.mul (.add (.const (m i : K)) (.var (.phase i))) (.const (c (m - n) i j)))
        (.add (.const (n j : K)) (.var (.phase j)))

def shiftedRealEntry (c : CoefficientTable K) (m n : Index) : ResidualTerm K F Y :=
  .sub (entry c m n) (if m = n then .var .energy else .const 0)

def rowRe (cR cI : CoefficientTable K) (m : Index) (n : Y) : ResidualTerm K F Y :=
  .sub (RingTerm.sumList (orderedModes F) fun j =>
      .sub (.mul (shiftedRealEntry cR m j.val) (.var (.trialRe j n)))
        (.mul (entry cI m j.val) (.var (.trialIm j n))))
    (.const (if m = n.val then 1 else 0))

def rowIm (cR cI : CoefficientTable K) (m : Index) (n : Y) : ResidualTerm K F Y :=
  RingTerm.sumList (orderedModes F) fun j =>
    .add (.mul (shiftedRealEntry cR m j.val) (.var (.trialIm j n)))
      (.mul (entry cI m j.val) (.var (.trialRe j n)))

def outputRe (cR cI : CoefficientTable K) (m : Index) : ResidualTerm K F Y :=
  RingTerm.sumList (orderedModes Y) fun n =>
    .sub (.mul (rowRe cR cI m n) (.var (.vectorRe n)))
      (.mul (rowIm cR cI m n) (.var (.vectorIm n)))

def outputIm (cR cI : CoefficientTable K) (m : Index) : ResidualTerm K F Y :=
  RingTerm.sumList (orderedModes Y) fun n =>
    .add (.mul (rowRe cR cI m n) (.var (.vectorIm n)))
      (.mul (rowIm cR cI m n) (.var (.vectorRe n)))

def vectorNorm : ResidualTerm K F Y :=
  RingTerm.sumList (orderedModes Y) fun n =>
    .add (.square (.var (.vectorRe n))) (.square (.var (.vectorIm n)))

def opMargin (cR cI : CoefficientTable K) (η : K) (T : Finset Index) : ResidualTerm K F Y :=
  .sub (.mul (.const η) vectorNorm)
    (RingTerm.sumList (orderedRows T) fun m =>
      .add ((outputRe cR cI m).square) ((outputIm cR cI m).square))

def frobenius (cR cI : CoefficientTable K) (T : Finset Index) : ResidualTerm K F Y :=
  RingTerm.sumList (orderedModes Y) fun n =>
    RingTerm.sumList (orderedRows T) fun m =>
      .add ((rowRe cR cI m n).square) ((rowIm cR cI m n).square)

def frobeniusMargin (cR cI : CoefficientTable K) (w : K) (T : Finset Index) :
    ResidualTerm K F Y :=
  .sub (.mul (.const w) (.sub (.const 1) (frobenius cR cI T))) (.var .energy)

@[simp] theorem polynomial_entry (c : CoefficientTable K) (m n : Index) :
    (entry (F := F) (Y := Y) c m n).polynomial = ResidualSemialgebraic.entry c m n := by
  simp [entry, ResidualSemialgebraic.entry, RingTerm.polynomial_sumList, RingTerm.polynomial,
    finRange3_sum]

@[simp] theorem polynomial_shiftedRealEntry (c : CoefficientTable K) (m n : Index) :
    (shiftedRealEntry (F := F) (Y := Y) c m n).polynomial =
      ResidualSemialgebraic.shiftedRealEntry c m n := by
  by_cases h : m = n <;> simp [shiftedRealEntry, ResidualSemialgebraic.shiftedRealEntry, h,
    RingTerm.polynomial]

@[simp] theorem polynomial_rowRe (cR cI : CoefficientTable K) (m : Index) (n : Y) :
    (rowRe (F := F) cR cI m n).polynomial = ResidualSemialgebraic.rowRe cR cI m n := by
  simp [rowRe, ResidualSemialgebraic.rowRe, RingTerm.polynomial_sumList, RingTerm.polynomial,
    orderedModes_sum]

@[simp] theorem polynomial_rowIm (cR cI : CoefficientTable K) (m : Index) (n : Y) :
    (rowIm (F := F) cR cI m n).polynomial = ResidualSemialgebraic.rowIm cR cI m n := by
  simp [rowIm, ResidualSemialgebraic.rowIm, RingTerm.polynomial_sumList, RingTerm.polynomial,
    Finset.sum_add_distrib, orderedModes_sum]

@[simp] theorem polynomial_outputRe (cR cI : CoefficientTable K) (m : Index) :
    (outputRe (F := F) (Y := Y) cR cI m).polynomial =
      ResidualSemialgebraic.outputRe cR cI m := by
  simp [outputRe, ResidualSemialgebraic.outputRe, RingTerm.polynomial_sumList, RingTerm.polynomial,
    orderedModes_sum]

@[simp] theorem polynomial_outputIm (cR cI : CoefficientTable K) (m : Index) :
    (outputIm (F := F) (Y := Y) cR cI m).polynomial =
      ResidualSemialgebraic.outputIm cR cI m := by
  simp [outputIm, ResidualSemialgebraic.outputIm, RingTerm.polynomial_sumList, RingTerm.polynomial,
    Finset.sum_add_distrib, orderedModes_sum]

@[simp] theorem polynomial_vectorNorm :
    (vectorNorm (K := K) (F := F) (Y := Y)).polynomial = vectorNormPolynomial := by
  simp [vectorNorm, vectorNormPolynomial, RingTerm.polynomial_sumList, RingTerm.polynomial,
    Finset.sum_add_distrib, orderedModes_sum]

@[simp] theorem polynomial_opMargin (cR cI : CoefficientTable K) (η : K) (T : Finset Index) :
    (opMargin (F := F) (Y := Y) cR cI η T).polynomial = opMarginPolynomial cR cI η T := by
  simp [opMargin, opMarginPolynomial, RingTerm.polynomial_sumList, RingTerm.polynomial,
    Finset.sum_add_distrib, orderedRows_sum]

@[simp] theorem polynomial_frobenius (cR cI : CoefficientTable K) (T : Finset Index) :
    (frobenius (F := F) (Y := Y) cR cI T).polynomial = frobeniusPolynomial cR cI T := by
  simp [frobenius, frobeniusPolynomial, RingTerm.polynomial_sumList, RingTerm.polynomial,
    Finset.sum_add_distrib, orderedRows_sum, orderedModes_sum]

@[simp] theorem polynomial_frobeniusMargin (cR cI : CoefficientTable K) (w : K) (T : Finset Index) :
    (frobeniusMargin (F := F) (Y := Y) cR cI w T).polynomial = frobeniusMarginPolynomial cR cI w T := by
  simp [frobeniusMargin, frobeniusMarginPolynomial, RingTerm.polynomial]

end ResidualTerm

/-- An ordered-ring formula with explicit finite blocks of bound variables.
A decision procedure can serialize a phase block by enumerating Fin 3,
a trial block as two copies of the product of the two ordered mode lists,
and a test-vector block as two copies of the ordered observation list. -/
inductive ResidualFormula (K : Type*) (F Y : Finset Index) where
  | positive : ResidualTerm K F Y → ResidualFormula K F Y
  | nonnegative : ResidualTerm K F Y → ResidualFormula K F Y
  | zero : ResidualTerm K F Y → ResidualFormula K F Y
  | both : ResidualFormula K F Y → ResidualFormula K F Y → ResidualFormula K F Y
  | implies : ResidualFormula K F Y → ResidualFormula K F Y → ResidualFormula K F Y
  | allEnergies : ResidualFormula K F Y → ResidualFormula K F Y
  | somePhase : ResidualFormula K F Y → ResidualFormula K F Y
  | someTrial : ResidualFormula K F Y → ResidualFormula K F Y
  | allVectors : ResidualFormula K F Y → ResidualFormula K F Y

namespace ResidualFormula

def Holds (μ : K →+* ℝ) : ResidualFormula K F Y →
    Phase → ℝ → (F → Y → ℝ) → (F → Y → ℝ) → (Y → ℝ) → (Y → ℝ) → Prop
  | .positive t, q, s, uR, uI, xR, xI => 0 < evaluation μ q s uR uI xR xI t.polynomial
  | .nonnegative t, q, s, uR, uI, xR, xI => 0 ≤ evaluation μ q s uR uI xR xI t.polynomial
  | .zero t, q, s, uR, uI, xR, xI => evaluation μ q s uR uI xR xI t.polynomial = 0
  | .both t u, q, s, uR, uI, xR, xI => Holds μ t q s uR uI xR xI ∧ Holds μ u q s uR uI xR xI
  | .implies t u, q, s, uR, uI, xR, xI => Holds μ t q s uR uI xR xI → Holds μ u q s uR uI xR xI
  | .allEnergies t, q, _, uR, uI, xR, xI => ∀ s, Holds μ t q s uR uI xR xI
  | .somePhase t, _, s, uR, uI, xR, xI => ∃ q, Holds μ t q s uR uI xR xI
  | .someTrial t, q, s, _, _, xR, xI => ∃ uR uI, Holds μ t q s uR uI xR xI
  | .allVectors t, q, s, uR, uI, _, _ => ∀ xR xI, Holds μ t q s uR uI xR xI

/-- Truth of a closed formula. The builders below bind all the free coordinates
their polynomials use. The displayed initial assignment gives zero to every
coordinate, so the interface also has a meaning on arbitrary formula inputs. -/
def TrueAt (μ : K →+* ℝ) (f : ResidualFormula K F Y) : Prop :=
  Holds μ f (fun _ => 0) 0 (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) (fun _ => 0)

def phaseCoordinate (i : Fin 3) : ResidualFormula K F Y :=
  .both
    (.nonnegative (.add (.mul (.const 2) (.var (.phase i))) (.const 1)))
    (.nonnegative (.sub (.const 1) (.mul (.const 2) (.var (.phase i)))))

def phaseBox : ResidualFormula K F Y :=
  .both (phaseCoordinate 0) (.both (phaseCoordinate 1) (phaseCoordinate 2))

def energyWindow (lo hi : K) : ResidualFormula K F Y :=
  .both (.nonnegative (.sub (.var .energy) (.const lo)))
    (.nonnegative (.sub (.const hi) (.var .energy)))

def operatorWindow (cR cI : CoefficientTable K) (η lo hi : K) (T : Finset Index) :
    ResidualFormula K F Y :=
  .allEnergies (.implies (energyWindow lo hi)
    (.somePhase (.someTrial (.both phaseBox
      (.allVectors (.implies (.zero (.sub ResidualTerm.vectorNorm (.const 1)))
        (.positive (ResidualTerm.opMargin cR cI η T))))))))

def frobeniusWindow (cR cI : CoefficientTable K) (w lo hi : K) (T : Finset Index) :
    ResidualFormula K F Y :=
  .allEnergies (.implies (energyWindow lo hi)
    (.somePhase (.someTrial (.both phaseBox (.positive (ResidualTerm.frobeniusMargin cR cI w T))))))

variable (μ : K →+* ℝ) (q : Phase) (s : ℝ) (uR uI : F → Y → ℝ) (xR xI : Y → ℝ)

private theorem holds_phaseCoordinate (i : Fin 3) :
    Holds μ (phaseCoordinate i) q s uR uI xR xI ↔
      0 ≤ 2 * q i + 1 ∧ 0 ≤ 1 - 2 * q i := by
  simp [phaseCoordinate, Holds, RingTerm.polynomial, evaluation, coordinate, map_ofNat]

private theorem holds_phaseBox :
    Holds μ phaseBox q s uR uI xR xI ↔ phaseFormula μ q s uR uI := by
  have hFormula (i : Fin 3) :
      (0 ≤ evaluation μ q s uR uI (fun _ => 0) (fun _ => 0) (phaseLowerPolynomial i) ∧
        0 ≤ evaluation μ q s uR uI (fun _ => 0) (fun _ => 0) (phaseUpperPolynomial i)) ↔
      0 ≤ 2 * q i + 1 ∧ 0 ≤ 1 - 2 * q i := by
    simp [evaluation, coordinate, phaseLowerPolynomial, phaseUpperPolynomial]
  simp only [phaseBox, Holds, holds_phaseCoordinate, phaseFormula, hFormula]
  constructor
  · intro h i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  · intro h
    exact ⟨h 0, h 1, h 2⟩

private theorem holds_energyWindow (lo hi : K) :
    Holds μ (energyWindow lo hi) q s uR uI xR xI ↔ s ∈ Icc (μ lo) (μ hi) := by
  simp [energyWindow, Holds, RingTerm.polynomial, evaluation, coordinate, sub_nonneg]

end ResidualFormula

theorem holds_operatorWindowSentence (μ : K →+* ℝ) (cR cI : CoefficientTable K)
    (η lo hi : K) (T : Finset Index) :
    (ResidualFormula.operatorWindow (F := F) (Y := Y) cR cI η lo hi T).TrueAt μ ↔
      operatorWindowFormula (F := F) (Y := Y) μ cR cI η lo hi T := by
  have hOne (q : Phase) (s : ℝ) (uR uI : F → Y → ℝ) (xR xI : Y → ℝ) :
      evaluation μ q s uR uI xR xI (C 1) = 1 := by simp [evaluation]
  simp only [ResidualFormula.TrueAt, ResidualFormula.operatorWindow, ResidualFormula.Holds,
    ResidualFormula.holds_energyWindow, ResidualFormula.holds_phaseBox,
    RingTerm.polynomial, ResidualTerm.polynomial_vectorNorm, ResidualTerm.polynomial_opMargin,
    map_sub, hOne, sub_eq_zero, operatorWindowFormula]

theorem holds_frobeniusWindowSentence (μ : K →+* ℝ) (cR cI : CoefficientTable K)
    (w lo hi : K) (T : Finset Index) :
    (ResidualFormula.frobeniusWindow (F := F) (Y := Y) cR cI w lo hi T).TrueAt μ ↔
      frobeniusWindowFormula (F := F) (Y := Y) μ cR cI w lo hi T := by
  simp only [ResidualFormula.TrueAt, ResidualFormula.frobeniusWindow, ResidualFormula.Holds,
    ResidualFormula.holds_energyWindow, ResidualFormula.holds_phaseBox,
    ResidualTerm.polynomial_frobeniusMargin, frobeniusWindowFormula]

end PeriodicAcoustic.ResidualSemialgebraic
