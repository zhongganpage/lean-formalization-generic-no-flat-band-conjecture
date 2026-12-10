import PeriodicAcoustic.Class227WindowCertificate
import PeriodicAcoustic.Class52GaussianEntries

/-! Integer entries of the exact Class 227 comparison at the larger endpoint. -/

open UnitAddTorus Matrix
open scoped Matrix ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Inertia.R159

open Class49 Class52

open private coreAngularLinear coreEntryEval axialStencilOffsets axialStencilOffsets_eq
  from PeriodicAcoustic.Class227FiniteCore
open private scaledGaussianOutputEntry_cast from PeriodicAcoustic.Class52GaussianEntries

/-- Match the box and the four omitted modes without searching the finite set. -/
def class227InCore (r : Index) : Bool :=
  decide ((-7 ≤ r 0 ∧ r 0 ≤ 7) ∧ (-5 ≤ r 1 ∧ r 1 ≤ 4) ∧ (-5 ≤ r 2 ∧ r 2 ≤ 4) ∧
    ¬ (r 0 = 0 ∧ (r 1 = -1 ∨ r 1 = 0) ∧ (r 2 = -1 ∨ r 2 = 0)))

theorem class227InCore_iff (r : Index) : class227InCore r = true ↔ r ∈ class227Core := by
  rw [mem_class227Core]
  simp only [class227InCore, decide_eq_true_eq, Class227PlaneLabel]

private def class227InOutputBox (r : Index) : Bool :=
  decide ((-7 ≤ r 0 ∧ r 0 ≤ 9) ∧ (-5 ≤ r 1 ∧ r 1 ≤ 6) ∧ (-5 ≤ r 2 ∧ r 2 ≤ 5))

private theorem class227InOutputBox_iff (r : Index) :
    class227InOutputBox r = true ↔ r ∈ class227AxialOutputBox := by
  simp [class227InOutputBox, class227AxialOutputBox, class227IndexEquiv, and_assoc]
  rfl

def class227AxialAllowed (j : Fin 5) (r : Index) : Bool :=
  class227InOutputBox r &&
    (axialStencilOffsets j).all (fun p => decide ((r - p) 0 = 0) || class227InCore (r - p))

theorem class227AxialAllowed_iff (j : Fin 5) (r : Index) :
    class227AxialAllowed j r = true ↔ r ∈ class227AxialOutputs j := by
  rw [class227AxialOutputs, Finset.mem_filter]
  simp only [class227AxialAllowed, Bool.and_eq_true, class227InOutputBox_iff, List.all_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, class227InCore_iff]

private def axialEntryOutputs (j : Fin 5) (r s : Index) : Finset Index :=
  (gaussianOutputsFrom (gaussianSquareStencil j) r ∩ gaussianOutputsFrom (gaussianSquareStencil j) s)
    |>.filter (fun l => class227AxialAllowed j l)

private theorem axialEntryOutputs_subset (j : Fin 5) (r s : Index) :
    axialEntryOutputs j r s ⊆ class227AxialOutputs j := by
  intro l hl
  exact (class227AxialAllowed_iff j l).mp (Finset.mem_filter.mp hl).2

private theorem axialEntry_zero_outside (j : Fin 5) (r s l : Index)
    (hl : l ∈ class227AxialOutputs j) (hn : l ∉ axialEntryOutputs j r s) :
    scaledGaussianOutputEntry j r s l = (0,0) := by
  have ho := (class227AxialAllowed_iff j l).mpr hl
  by_cases hr : l ∈ gaussianOutputsFrom (gaussianSquareStencil j) r
  · have hs : l ∉ gaussianOutputsFrom (gaussianSquareStencil j) s :=
      fun h => hn (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hr,h⟩,ho⟩)
    simp [scaledGaussianOutputEntry,gaussianAmplitude_eq_zero_of_not_reached _ _ _ hs,
      gaussianConjProduct]
  · simp [scaledGaussianOutputEntry,gaussianAmplitude_eq_zero_of_not_reached _ _ _ hr,
      gaussianConjProduct]

def class227AngularSquareInt (j : Fin 3) (r : Index) : ℤ := (2 * r j + 1)^2

theorem class227AngularSquareInt_cast (j : Fin 3) (r : Index) :
    (class227AngularSquareInt j r : ℝ) = angularCornerSquare j r := by
  simp [class227AngularSquareInt, angularCornerSquare]

def class227CornerDiffInt (r : Index) : ℤ :=
  class227AngularSquareInt 1 r - class227AngularSquareInt 2 r

theorem class227CornerDiffInt_cast (r : Index) :
    (class227CornerDiffInt r : ℝ) = angularCornerDifference r := by
  simp [class227CornerDiffInt, angularCornerDifference, class227AngularSquareInt_cast]

def class227AngularSignInt (r : Index) : ℤ :=
  if 0 ≤ class227CornerDiffInt r then 1 else -1

theorem class227AngularSignInt_cast (r : Index) :
    (class227AngularSignInt r : ℝ) = angularSign r := by
  have h : 0 ≤ class227CornerDiffInt r ↔ 0 ≤ angularCornerDifference r := by
    rw [← class227CornerDiffInt_cast]
    exact_mod_cast (Iff.rfl : (0 ≤ class227CornerDiffInt r) ↔ _)
  simp [class227AngularSignInt, angularSign, h]

private def angularEntryOutputs (r : Index) : Finset Index :=
  ({r, r + angularAxialStep} : Finset Index).filter
    (fun l => class227InCore l && class227InCore (l - angularAxialStep))

private theorem angularEntryOutputs_subset (r : Index) :
    angularEntryOutputs r ⊆ class227AngularOutputs := by
  intro l hl
  obtain ⟨_,h⟩ := Finset.mem_filter.mp hl
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1,h2⟩ := h
  exact Finset.mem_filter.mpr ⟨(class227InCore_iff _).mp h1,(class227InCore_iff _).mp h2⟩

def class227AngularAmplitudeInt (s : ℤ) (r l : Index) : ℤ :=
  (if r = l then 1 else 0) +
    (if r = l - angularAxialStep then s * class227AngularSignInt l else 0)

theorem class227AngularEntry_cast (s : ℤ) (r : class227Core) (l : Index)
    (hl : l ∈ class227AngularOutputs) :
    (class227AngularAmplitudeInt s r l : ℂ) = class227AngularEntry s l r := by
  have h1 := (Finset.mem_filter.mp hl).1
  have h2 := (Finset.mem_filter.mp hl).2
  have hv1 : (r : Index) = l ↔ (r : class227Core) = ⟨l,h1⟩ :=
    ⟨fun h => Subtype.ext h,congrArg Subtype.val⟩
  have hv2 : (r : Index) = l - angularAxialStep ↔
      (r : class227Core) = ⟨l - angularAxialStep,h2⟩ :=
    ⟨fun h => Subtype.ext h,congrArg Subtype.val⟩
  have hs : (class227AngularSignInt l : ℂ) = (angularSign l : ℂ) := by
    exact_mod_cast class227AngularSignInt_cast l
  simp only [class227AngularEntry,coreAngularLinear, coreEntryEval, h1,h2,dite_true,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,
    class227AngularAmplitudeInt, Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero,
    Int.cast_mul, Complex.ofReal_mul, Complex.ofReal_intCast, hs, hv1,hv2,
    Pi.single_apply, eq_comm]
  split_ifs <;> ring

private theorem angularEntry_zero_outside (s : ℤ) (r : Index) (l : Index)
    (hl : l ∈ class227AngularOutputs) (hn : l ∉ angularEntryOutputs r) :
    class227AngularAmplitudeInt s r l = 0 := by
  obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hl
  have h : l ∉ ({r,r+angularAxialStep} : Finset Index) :=
    fun hm => hn (Finset.mem_filter.mpr ⟨hm,by
      simp [(class227InCore_iff _).mpr h1, (class227InCore_iff _).mpr h2]⟩)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
  have hne : r ≠ l - angularAxialStep := fun he => h.2 (sub_eq_iff_eq_add.mp he.symm)
  simp [class227AngularAmplitudeInt, Ne.symm h.1,hne]

def class227ScaledAngular (s : ℤ) (r t : Index) : ℤ :=
  ∑ l ∈ angularEntryOutputs r,
    625 * |class227CornerDiffInt l| * class227AngularAmplitudeInt s r l *
      class227AngularAmplitudeInt s t l

def class227ScaledAxial (r t : Index) : ℤ × ℤ :=
  (25 * ∑ j : Fin 5, ∑ l ∈ axialEntryOutputs j r t, (scaledGaussianOutputEntry j r t l).1,
   25 * ∑ j : Fin 5, ∑ l ∈ axialEntryOutputs j r t, (scaledGaussianOutputEntry j r t l).2)

def class227ScaledDiagonal (r : Index) : ℤ :=
  100 * (r 0)^2 + 2500 * min (class227AngularSquareInt 1 r) (class227AngularSquareInt 2 r) - 5200

theorem class227ScaledDiagonal_cast (r : Index) :
    (class227ScaledDiagonal r : ℝ) = 1250 * (class227CoreDiagonal r-104/25) := by
  rw [class227_core_diagonal_scaled_1250]
  simp [class227ScaledDiagonal, angularCornerMin, Int.cast_min, class227AngularSquareInt_cast]

def class227IntegerEntry (s : ℤ) (r t : Index) : ℤ × ℤ :=
  let v := class227ScaledAxial r t
  ((if r = t then class227ScaledDiagonal r else 0) + class227ScaledAngular s r t + v.1, v.2)

private theorem complexOfGaussian_finsetSum {α : Type*} (S : Finset α) (u : α → ℤ × ℤ) :
    complexOfGaussian (∑ a ∈ S, (u a).1, ∑ a ∈ S, (u a).2) =
      ∑ a ∈ S, complexOfGaussian (u a) := by
  apply Complex.ext <;> simp [complexOfGaussian, Complex.re_sum, Complex.im_sum]

private theorem complexOfGaussian_mul_int (d : ℤ) (u : ℤ × ℤ) :
    complexOfGaussian (d*u.1,d*u.2) = (d : ℂ) * complexOfGaussian u := by
  apply Complex.ext <;> simp [complexOfGaussian, Complex.mul_re, Complex.mul_im]

/-- The executable Gaussian integer entry is exactly 1250 times the
corresponding entry of the physical finite matrix. -/
theorem class227IntegerEntry_cast (s : ℤ) (r t : class227Core) :
    complexOfGaussian (class227IntegerEntry s r t) =
      (1250 : ℂ) * class227CoreMatrix s (104/25) r t := by
  have hDiag :
      ((if (r : Index) = (t : Index) then class227ScaledDiagonal r else 0 : ℤ) : ℂ) =
        (1250 : ℂ) * (Matrix.diagonal fun u : class227Core =>
          ((class227CoreDiagonal u-104/25 : ℝ) : ℂ)) r t := by
    by_cases h : r=t
    · subst t
      simp only [ite_true, Matrix.diagonal_apply_eq]
      exact_mod_cast class227ScaledDiagonal_cast (r : Index)
    · simp [h,show (r : Index) ≠ (t : Index) from fun hh => h (Subtype.ext hh)]
  have hAng :
      (class227ScaledAngular s r t : ℂ) =
        (1250 : ℂ) * (∑ l ∈ class227AngularOutputs, ((|angularCornerDifference l|/2 : ℝ) : ℂ) •
          Matrix.gram ℂ (class227AngularEntry s l)) r t := by
    unfold class227ScaledAngular
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.gram_apply,
      Int.cast_sum, Int.cast_mul, Int.cast_ofNat, Finset.mul_sum]
    rw [show (∑ l ∈ angularEntryOutputs (r : Index),
          (625:ℂ) * (↑(|class227CornerDiffInt l|) : ℂ) *
            (class227AngularAmplitudeInt s r l : ℂ) * (class227AngularAmplitudeInt s t l : ℂ)) =
        ∑ l ∈ class227AngularOutputs,
          (625:ℂ) * (↑(|class227CornerDiffInt l|) : ℂ) *
            (class227AngularAmplitudeInt s r l : ℂ) * (class227AngularAmplitudeInt s t l : ℂ) from
      Finset.sum_subset (angularEntryOutputs_subset _) fun l hl hn => by
        simp [angularEntry_zero_outside s r l hl hn]]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hDiffAbs : ((|class227CornerDiffInt l| : ℤ) : ℂ) = (|angularCornerDifference l| : ℝ) := by
      have h : ((|class227CornerDiffInt l| : ℤ) : ℝ) = |angularCornerDifference l| := by
        rw [Int.cast_abs, class227CornerDiffInt_cast]
      simpa only [Complex.ofReal_intCast] using congrArg (fun z : ℝ => (z : ℂ)) h
    have hReal : conj (class227AngularEntry s l r) = class227AngularEntry s l r := by
      rw [← class227AngularEntry_cast s r l hl, map_intCast]
    rw [hDiffAbs, class227AngularEntry_cast s r l hl, class227AngularEntry_cast s t l hl,
      RCLike.inner_apply', hReal]
    push_cast
    ring
  have hAx :
      complexOfGaussian (class227ScaledAxial r t) =
        (1250 : ℂ) * (∑ j : Fin 5, ∑ l ∈ class227AxialOutputs j,
          (((squareWeightNumerator j : ℝ)/50 : ℝ) : ℂ) •
          Matrix.gram ℂ (finiteStencilEntry (squareStencil j) class227Core l)) r t := by
    let f (j : Fin 5) : ℤ × ℤ :=
      (∑ l ∈ axialEntryOutputs j r t, (scaledGaussianOutputEntry j r t l).1,
       ∑ l ∈ axialEntryOutputs j r t, (scaledGaussianOutputEntry j r t l).2)
    let V : ℤ × ℤ := (∑ j, (f j).1, ∑ j, (f j).2)
    change complexOfGaussian (25*V.1,25*V.2) = _
    rw [complexOfGaussian_mul_int]
    have hv : complexOfGaussian V = ∑ j, complexOfGaussian (f j) :=
      complexOfGaussian_finsetSum _ _
    rw [hv]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.gram_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold f
    rw [complexOfGaussian_finsetSum, Finset.mul_sum]
    rw [Finset.sum_subset (axialEntryOutputs_subset j r t) (fun l hl hn => by
        rw [axialEntry_zero_outside j r t l hl hn]
        apply Complex.ext <;> simp [complexOfGaussian])]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [scaledGaussianOutputEntry_cast j class227Core r t l]
    push_cast
    ring
  have hFirst : complexOfGaussian (class227IntegerEntry s r t) =
      ((if (r : Index) = (t : Index) then class227ScaledDiagonal r else 0 : ℤ) : ℂ) +
      (class227ScaledAngular s r t : ℂ) + complexOfGaussian (class227ScaledAxial r t) := by
    by_cases ht : r = t <;> apply Complex.ext <;> simp [ht, class227IntegerEntry, complexOfGaussian]
  rw [hFirst, hDiag, hAng, hAx]
  simp only [class227CoreMatrix, Matrix.add_apply]
  ring

end PeriodicAcoustic.Inertia.R159
