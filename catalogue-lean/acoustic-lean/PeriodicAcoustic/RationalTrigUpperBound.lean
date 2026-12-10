import PeriodicAcoustic.RationalComplexFourier
import PeriodicAcoustic.AffineCollisionContinuation
import Mathlib.Algebra.Order.Archimedean.Basic

/-! A computable global upper bound from the rational Fourier data, and a
rational lower bound for every uniformly elliptic rational tensor. -/

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.RationalTrigTensor

private def entryMajorant (A : RationalTrigTensor) (i j : Fin 3) : ℚ :=
  |A.background i j| + ∑ g ∈ A.frequencies, 2 * (|(A.amplitude g i j).re| + |(A.amplitude g i j).im|)

private theorem entryMajorant_nonneg (A : RationalTrigTensor) (i j : Fin 3) :
    0 ≤ A.entryMajorant i j := by
  unfold entryMajorant
  exact add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (by norm_num) (add_nonneg (abs_nonneg _) (abs_nonneg _)))

/-- Common absolute bound for the entries of the spatial tensor. -/
def rationalEntryBound (A : RationalTrigTensor) : ℚ :=
  ∑ i, ∑ j, A.entryMajorant i j

theorem rationalEntryBound_nonneg (A : RationalTrigTensor) : 0 ≤ A.rationalEntryBound :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => A.entryMajorant_nonneg i j

private theorem abs_fourier_term_le (b : GaussianRat) (g : Index) (x : Cell) :
    |(GaussianRat.toComplex b * mFourier g x).re| ≤ |(b.re : ℝ)| + |(b.im : ℝ)| := by
  have hchar : ‖mFourier g x‖ ≤ 1 := ((mFourier g).norm_coe_le_norm x).trans_eq mFourier_norm
  calc
    _ ≤ ‖GaussianRat.toComplex b * mFourier g x‖ := Complex.abs_re_le_norm _
    _ = ‖GaussianRat.toComplex b‖ * ‖mFourier g x‖ := norm_mul _ _
    _ ≤ ‖GaussianRat.toComplex b‖ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hchar (norm_nonneg (GaussianRat.toComplex b))
    _ ≤ _ := by
      simpa only [GaussianRat.toComplex_eq] using Complex.norm_le_abs_re_add_abs_im (GaussianRat.toComplex b)

theorem rationalEntryBound_spec (A : RationalTrigTensor) (x : Cell) (i j : Fin 3) :
    |A.toTrig.field x i j| ≤ (A.rationalEntryBound : ℝ) := by
  have hlocal : |A.toTrig.field x i j| ≤ (A.entryMajorant i j : ℝ) := by
    simp only [TrigTensor.field, RationalTrigTensor.toTrig, entryMajorant, Rat.cast_add,
      Rat.cast_abs, Rat.cast_sum, Rat.cast_mul, Rat.cast_ofNat]
    apply (abs_add_le _ _).trans
    apply add_le_add_right
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro g _
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (abs_fourier_term_le (A.amplitude g i j) g x) (by norm_num)
  have hsum : A.entryMajorant i j ≤ A.rationalEntryBound := by
    calc
      A.entryMajorant i j ≤ ∑ l, A.entryMajorant i l :=
        Finset.single_le_sum (fun l _ => A.entryMajorant_nonneg i l) (Finset.mem_univ j)
      _ ≤ A.rationalEntryBound :=
        Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => A.entryMajorant_nonneg k l)
          (Finset.mem_univ i)
  exact hlocal.trans (by exact_mod_cast hsum)

/-- A computable rational bound on the absolute real quadratic form, in
units of the squared Euclidean norm of its argument. -/
def rationalUpperBound (A : RationalTrigTensor) : ℚ :=
  3 * A.rationalEntryBound

theorem rationalUpperBound_nonneg (A : RationalTrigTensor) : 0 ≤ A.rationalUpperBound :=
  mul_nonneg (by norm_num) A.rationalEntryBound_nonneg

theorem rationalUpperBound_abs_spec (A : RationalTrigTensor) (x : Cell) (v : Phase) :
    |∑ i, ∑ j, A.toTrig.field x i j * (v i * v j)| ≤
      (A.rationalUpperBound : ℝ) * (∑ i, v i ^ 2) := by
  have hb : 0 ≤ (A.rationalEntryBound : ℝ) := by exact_mod_cast A.rationalEntryBound_nonneg
  simpa only [rationalUpperBound, Rat.cast_mul, Rat.cast_ofNat] using
    quadratic_abs_le_of_entry_bound A.toTrig.field (A.rationalEntryBound : ℝ) hb A.rationalEntryBound_spec x v

theorem rationalUpperBound_spec (A : RationalTrigTensor) (x : Cell) (v : Phase) :
    ∑ i, ∑ j, A.toTrig.field x i j * (v i * v j) ≤
      (A.rationalUpperBound : ℝ) * (∑ i, v i ^ 2) :=
  (le_abs_self _).trans (A.rationalUpperBound_abs_spec x v)

theorem exists_rational_elliptic_lower (A : RationalTrigTensor) {a : ℝ} (ha : 0 < a)
    (hell : RealElliptic A.toTrig.field a) :
    ∃ b : ℚ, 0 < b ∧ (b : ℝ) < a ∧ RealElliptic A.toTrig.field (b : ℝ) := by
  obtain ⟨b, hb, hba⟩ := exists_rat_btwn ha
  refine ⟨b, by exact_mod_cast hb, hba, fun x v => ?_⟩
  exact (mul_le_mul_of_nonneg_right hba.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (hell x v)

end PeriodicAcoustic.RationalTrigTensor
