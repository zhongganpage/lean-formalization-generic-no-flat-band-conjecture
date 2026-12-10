import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The physical-momentum gaps on the three-dimensional unit torus. -/

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace PeriodicAcoustic

abbrev Index := Fin 3 → ℤ
abbrev Phase := Fin 3 → ℝ

def momentum (k : Phase) (n : Index) (j : Fin 3) : ℝ :=
  2 * Real.pi * (n j : ℝ) + k j

def modeWeight (k : Phase) (n : Index) : ℝ :=
  ∑ j, momentum k n j ^ 2

def corner : Phase := fun _ => Real.pi

def mass (u : Index → ℂ) : ℝ := ∑' n, ‖u n‖ ^ 2

def kinetic (k : Phase) (u : Index → ℂ) : ℝ :=
  ∑' n, modeWeight k n * ‖u n‖ ^ 2

theorem modeWeight_nonneg (k : Phase) (n : Index) : 0 ≤ modeWeight k n :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Every nonzero integral mode has at least one component of absolute value one or larger. -/
theorem periodic_mode_gap (n : Index) (hn : n ≠ 0) :
    4 * Real.pi ^ 2 ≤ modeWeight 0 n := by
  classical
  have h : ∃ j, n j ≠ 0 := by
    by_contra! hf
    exact hn (funext hf)
  obtain ⟨j, hj⟩ := h
  have hs : (1 : ℝ) ≤ (n j : ℝ) ^ 2 := by
    have hi : (1 : ℤ) ≤ (n j) ^ 2 := by
      have hp : 0 < (n j) ^ 2 := sq_pos_of_ne_zero hj
      omega
    exact_mod_cast hi
  have hmul := mul_le_mul_of_nonneg_left hs (show 0 ≤ 4 * Real.pi ^ 2 by positivity)
  calc
    4 * Real.pi ^ 2 ≤ momentum 0 n j ^ 2 := by
      simp only [momentum, Pi.zero_apply, add_zero]
      nlinarith only [hmul]
    _ ≤ modeWeight 0 n := Finset.single_le_sum (fun i _ => sq_nonneg (momentum 0 n i))
      (Finset.mem_univ j)

/-- At the corner each of the three momenta is an odd integer times π. -/
theorem corner_mode_gap (n : Index) : 3 * Real.pi ^ 2 ≤ modeWeight corner n := by
  have hcomponent (j : Fin 3) : Real.pi ^ 2 ≤ momentum corner n j ^ 2 := by
    have hn : 2 * n j + 1 ≠ 0 := by omega
    have hi : (1 : ℤ) ≤ (2 * n j + 1) ^ 2 := by
      have hp := sq_pos_of_ne_zero hn
      omega
    have hr : (1 : ℝ) ≤ (2 * (n j : ℝ) + 1) ^ 2 := by exact_mod_cast hi
    calc
      Real.pi ^ 2 = Real.pi ^ 2 * 1 := (mul_one _).symm
      _ ≤ Real.pi ^ 2 * (2 * (n j : ℝ) + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left hr (sq_nonneg _)
      _ = momentum corner n j ^ 2 := by unfold momentum corner; ring
  calc
    3 * Real.pi ^ 2 = ∑ _j : Fin 3, Real.pi ^ 2 := by simp
    _ ≤ modeWeight corner n := Finset.sum_le_sum fun j _ => hcomponent j

private theorem sum_gap (k : Phase) (u : Index → ℂ) (c : ℝ)
    (hm : Summable fun n => ‖u n‖ ^ 2)
    (hk : Summable fun n => modeWeight k n * ‖u n‖ ^ 2)
    (h : ∀ n, c * ‖u n‖ ^ 2 ≤ modeWeight k n * ‖u n‖ ^ 2) :
    c * mass u ≤ kinetic k u := by
  unfold mass kinetic
  rw [← tsum_mul_left]
  exact (hm.mul_left c).tsum_le_tsum h hk

theorem periodic_gap (u : Index → ℂ) (h0 : u 0 = 0)
    (hm : Summable fun n => ‖u n‖ ^ 2)
    (hk : Summable fun n => modeWeight 0 n * ‖u n‖ ^ 2) :
    4 * Real.pi ^ 2 * mass u ≤ kinetic 0 u := by
  apply sum_gap 0 u _ hm hk
  intro n
  by_cases hn : n = 0
  · simp [hn, h0]
  · exact mul_le_mul_of_nonneg_right (periodic_mode_gap n hn) (sq_nonneg _)

theorem corner_gap (u : Index → ℂ)
    (hm : Summable fun n => ‖u n‖ ^ 2)
    (hk : Summable fun n => modeWeight corner n * ‖u n‖ ^ 2) :
    3 * Real.pi ^ 2 * mass u ≤ kinetic corner u := by
  exact sum_gap corner u _ hm hk fun n =>
    mul_le_mul_of_nonneg_right (corner_mode_gap n) (sq_nonneg _)

-- Use the same normalized Haar measure as the torus Fourier basis.
local instance circleHaarMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- The Fourier-side mass is the physical squared L² integral, in the unit-period convention. -/
theorem mass_fourierCoeff
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 3)))) :
    mass (UnitAddTorus.mFourierCoeff f) = ∫ x, ‖f x‖ ^ 2 :=
  (UnitAddTorus.hasSum_sq_mFourierCoeff f).tsum_eq

/-- Componentwise Parseval identifies the Fourier kinetic energy with the physical
energy of the shifted gradient. No summability of that weighted series is assumed. -/
theorem gradient_parseval (k : Phase)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 3))))
    (G : Fin 3 → Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 3))))
    (hg : ∀ j n, UnitAddTorus.mFourierCoeff (G j) n =
      (momentum k n j : ℂ) * UnitAddTorus.mFourierCoeff f n) :
    HasSum (fun n => modeWeight k n * ‖UnitAddTorus.mFourierCoeff f n‖ ^ 2)
      (∑ j, ∫ x, ‖G j x‖ ^ 2) := by
  have h : HasSum (fun n => ∑ j, ‖UnitAddTorus.mFourierCoeff (G j) n‖ ^ 2)
      (∑ j, ∫ x, ‖G j x‖ ^ 2) :=
    hasSum_sum fun j _ => UnitAddTorus.hasSum_sq_mFourierCoeff (G j)
  simpa only [hg, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    modeWeight, Finset.sum_mul] using h

end PeriodicAcoustic
