import PeriodicAcoustic.Class59RetainedFourierOperator
import PeriodicAcoustic.Class59LineHarmonics
import PeriodicAcoustic.Class59SignedComparison

/-! The literal line-average matrix symbol and a weighted absolute-entry
criterion for its complex quadratic lower bound. -/

noncomputable section

open Matrix UnitAddTorus
open scoped BigOperators ComplexConjugate Matrix

namespace PeriodicAcoustic.Class59

/-- Retain exactly the transverse Fourier labels parallel to the line. -/
def retainedMatrixOnLine (k : Fin 5) (y : Class43.TransverseCell) :
    Matrix RetainedRow RetainedRow ℂ :=
  fun i j => ∑ q ∈ retainedTransverseSupport, if lineKeeps k q then
    retainedComplexCoefficient q i j*mFourier q y else 0

theorem lineKeeps_neg (k : Fin 5) (q : TransverseMode) :
    lineKeeps k (-q) ↔ lineKeeps k q := by
  unfold lineKeeps
  change resonantShift k 0 * -(q 1) - resonantShift k 1 * -(q 0) = 0 ↔ _
  rw [show resonantShift k 0 * -(q 1) - resonantShift k 1 * -(q 0) =
    -(resonantShift k 0 * q 1 - resonantShift k 1 * q 0) by ring, neg_eq_zero]

theorem retainedMatrixOnLine_eq_directional (k : Fin 5) (y : Class43.TransverseCell) (i j : RetainedRow) :
    retainedMatrixOnLine k y i j = retainedComplexCoefficient 0 i j +
      ∑ q, if lineKeeps k (resonantShift q) then
        retainedComplexCoefficient (resonantShift q) i j*mFourier (resonantShift q) y +
        retainedComplexCoefficient (-resonantShift q) i j*mFourier (-resonantShift q) y else 0 := by
  classical
  have hPos : Function.Injective resonantShift := by
    have h : ∀ i j : Fin 5, resonantShift i = resonantShift j → i = j := by decide +kernel
    exact fun _ _ he => h _ _ he
  have hNeg : Function.Injective (fun q => -resonantShift q) := fun _ _ h => hPos (neg_injective h)
  have hZero : (0 : TransverseMode) ∉
      ((Finset.univ.image resonantShift) ∪ (Finset.univ.image fun q => -resonantShift q)) := by decide +kernel
  have hDisjoint : Disjoint (Finset.univ.image resonantShift)
      (Finset.univ.image fun q => -resonantShift q) := by decide +kernel
  have h0 : lineKeeps k 0 := by simp [lineKeeps]
  unfold retainedMatrixOnLine retainedTransverseSupport
  rw [Finset.sum_insert hZero, Finset.sum_union hDisjoint,
    Finset.sum_image (fun _ _ _ _ he => hPos he), Finset.sum_image (fun _ _ _ _ he => hNeg he),
    ← Finset.sum_add_distrib]
  simp only [h0, ite_true, mFourier_zero, ContinuousMap.one_apply, mul_one]
  apply congrArg (retainedComplexCoefficient 0 i j + ·)
  apply Finset.sum_congr rfl
  intro q _
  simp only [lineKeeps_neg]
  split <;> simp_all

theorem retainedMatrixOnLine_twice_horizontal (y : Class43.TransverseCell) :
    retainedMatrixOnLine 1 y = retainedMatrixOnLine 0 y := by
  ext i j
  simp only [retainedMatrixOnLine, lineKeeps_twice_horizontal]

theorem transverseCharacter_norm (q : TransverseMode) (y : Class43.TransverseCell) :
    ‖mFourier q y‖ = 1 := by
  simp [mFourier, Fin.prod_univ_two, fourier_apply, Circle.norm_coe]

/-- A symmetric absolute-entry bound with certified positive row weights
controls the real quadratic form of an arbitrary complex matrix. -/
theorem weighted_complex_matrix_gap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (A : Matrix ι ι ℝ) (x g : ι → ℝ)
    (hx : ∀ i, 0 < x i) (hA : ∀ i j, 0 ≤ A i j) (hSym : ∀ i j, A i j = A j i)
    (hDiag : ∀ i, A i i = 0) (hOff : ∀ i j, i ≠ j → ‖M i j‖ ≤ A i j)
    (hRows : ∀ i, g i + (∑ j, A i j*x j)/x i ≤ (M i i).re) (u : ι → ℂ) :
    (∑ i, g i*‖u i‖^2) ≤ (star u ⬝ᵥ (M *ᵥ u)).re := by
  have hUpper := weighted_row_upper A hA hSym x (fun i => ‖u i‖) hx
  have hDiagSum := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_right (hRows i) (sq_nonneg ‖u i‖))
  simp only [add_mul, Finset.sum_add_distrib] at hDiagSum
  have hTerm (i j : ι) :
      (if j = i then (M i i).re*‖u i‖^2 else 0)-A i j*‖u i‖*‖u j‖ ≤
        (conj (u i)*M i j*u j).re := by
    by_cases h : j = i
    · subst j
      simp only [ite_true, hDiag, zero_mul, sub_zero]
      rw [mul_comm (conj (u i)) (M i i), mul_assoc, ← Complex.normSq_eq_conj_mul_self,
        Complex.normSq_eq_norm_sq]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, le_refl]
    · rw [ite_eq_right h, zero_sub]
      have hn : ‖conj (u i)*M i j*u j‖ ≤ A i j*‖u i‖*‖u j‖ := by
        rw [norm_mul, norm_mul, Complex.norm_conj, mul_comm ‖u i‖]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hOff i j (Ne.symm h)) (norm_nonneg _)) (norm_nonneg _)
      have hre := (abs_le.mp (Complex.abs_re_le_norm (conj (u i)*M i j*u j))).1
      linarith only [hn,hre]
  have hLower := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => hTerm i j))
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hLower
  simp only [dotProduct, mulVec, Finset.mul_sum, Complex.re_sum, Pi.star_apply, Complex.star_def]
  simp only [← mul_assoc]
  linarith only [hUpper,hDiagSum,hLower]

end PeriodicAcoustic.Class59
