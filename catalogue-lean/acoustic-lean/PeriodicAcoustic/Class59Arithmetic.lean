import PeriodicAcoustic.Class59ResonantGeometry
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact rational pair-norm majorants for the Class 59 comparison. -/

open Matrix
open scoped BigOperators Matrix

namespace PeriodicAcoustic.Class59

/-- Axial input majorants, grouped by reflected row pairs. -/
def axialHarmonicQ (j : ℕ) : ℚ :=
  if j = 0 then 23/10 else if j = 1 then 1/2 else if j = 2 then 49/100 else 0

def axialPairCoefficientQ (i : Fin 4) (j : Fin 6) : ℚ :=
  axialHarmonicQ (i.val - j.val + (j.val - i.val)) + axialHarmonicQ (i.val + j.val + 1)

def momentumSqQ (j : ℕ) : ℚ :=
  ((j : ℚ) + 1/2)^2 + 49/100

def B : Matrix (Fin 4) (Fin 6) ℚ :=
  !![208/100, 141/100, 110/100, 0,       0,      0;
     141/100, 631/100, 215/100, 290/100, 0,      0;
     110/100, 215/100, 1551/100,464/100, 580/100,0;
     0,       290/100, 464/100, 2931/100,813/100,970/100]

theorem axialPair_certificate : ∀ i j, 0 ≤ B i j ∧ 0 ≤ axialPairCoefficientQ i j ∧
    (axialPairCoefficientQ i j)^2 * (momentumSqQ i.val * momentumSqQ j.val) ≤ (B i j)^2 := by
  intro i
  fin_cases i <;> decide +kernel

theorem axialPair_bound (i : Fin 4) (j : Fin 6) :
    (axialPairCoefficientQ i j : ℝ) *
      Real.sqrt ((momentumSqQ i.val : ℝ) * (momentumSqQ j.val : ℝ)) ≤ (B i j : ℝ) := by
  obtain ⟨hB, ha, hsq⟩ := axialPair_certificate i j
  have hM (n : ℕ) : 0 ≤ momentumSqQ n := by unfold momentumSqQ; positivity
  have hd : 0 ≤ (momentumSqQ i.val : ℝ) * (momentumSqQ j.val : ℝ) :=
    mul_nonneg (by exact_mod_cast hM i.val) (by exact_mod_cast hM j.val)
  have hB' : 0 ≤ (B i j : ℝ) := by exact_mod_cast hB
  have ha' : 0 ≤ (axialPairCoefficientQ i j : ℝ) := by exact_mod_cast ha
  have hsq' : (axialPairCoefficientQ i j : ℝ)^2 *
      ((momentumSqQ i.val : ℝ) * (momentumSqQ j.val : ℝ)) ≤ (B i j : ℝ)^2 := by
    exact_mod_cast hsq
  rw [← Real.sq_sqrt hd, ← mul_pow] at hsq'
  have hx : 0 ≤ (axialPairCoefficientQ i j : ℝ) *
      Real.sqrt ((momentumSqQ i.val : ℝ) * (momentumSqQ j.val : ℝ)) :=
    mul_nonneg ha' (Real.sqrt_nonneg _)
  nlinarith

/-- Oscillatory pair-norm majorants in the displayed order of shifts. -/
def firstHarmonicBase : Matrix (Fin 4) (Fin 4) ℚ :=
  !![1058/1000, 2, 0, 0;
     2,         0, 4, 0;
     0,         4, 0, 6;
     0,         0, 6, 0]

def firstHarmonicModulus : Fin 5 → ℚ := ![15/100, 75/1000, 10/100, 5/100, 5/100]

def secondHarmonicVertical : Matrix (Fin 4) (Fin 4) ℚ :=
  !![0,        868/1000, 147/100, 0;
     868/1000, 0,        0,       245/100;
     147/100,  0,        0,       0;
     0,        245/100,  0,       0]

def J (q : Fin 5) : Matrix (Fin 4) (Fin 4) ℚ :=
  firstHarmonicModulus q • firstHarmonicBase +
    (if q = 0 then diagonal ![60/100, 180/100, 300/100, 220/100] else 0) +
    (if q = 2 then diagonal ![5/100, 15/100, 25/100, 35/100] else 0) +
    (if q = 4 then secondHarmonicVertical else 0)

def extend (A : Matrix (Fin 4) (Fin 6) ℚ) : Matrix (Fin 6) (Fin 6) ℚ :=
  fun i j => if hi : i.val < 4 then A ⟨i.val, hi⟩ j else 0

def C (q : Fin 5) : Matrix (Fin 6) (Fin 6) ℚ :=
  fun i j => (extend (J q * B) i j + extend (J q * B) j i)/2

def gap : Fin 6 → ℚ := ![10/100, 56/100, 85/100, 119/100, 18/100, 22/100]

def nu : Fin 4 → ℚ := ![387/100, 187/100, 147/100, 0]

def G : Matrix (Fin 6) (Fin 6) ℚ := diagonal gap

def lowDiskWeight : Fin 4 → ℚ := fun i => gap (i.castLE (by decide)) + nu i

def R : Matrix (Fin 6) (Fin 6) ℚ :=
  fun i j =>
    2 * (∑ q : Fin 5, C q i j * ((detuningThreshold q)⁻¹ + diskWidth⁻¹)) +
      (Bᵀ * diagonal lowDiskWeight * B) i j / diskWidth^2

def testVector : Fin 6 → ℚ := ![1, 53/100, 59/100, 45/100, 66/100, 32/100]

def rxUpper : Fin 6 → ℚ :=
  ![9745/100000, 28889/100000, 48886/100000, 52285/100000, 11552/100000, 6904/100000]

theorem first_center_rounding :
    (1/2 : ℚ) * (2 + (74/100)/(7/10)) + 868/1000 + 147/100 < nu 0 ∧
    ((25/100 + 49/100)/(7/10) : ℚ) < 1058/1000 := by
  decide +kernel

theorem R_symmetric (i j : Fin 6) : R i j = R j i := by
  unfold R
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro q _
    rw [C, C, add_comm (extend (J q * B) i j)]
  · congr 1
    rw [Matrix.mul_apply (M := Bᵀ * diagonal lowDiskWeight) (N := B) (i := i) (k := j),
      Matrix.mul_apply (M := Bᵀ * diagonal lowDiskWeight) (N := B) (i := j) (k := i)]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
    apply Finset.sum_congr rfl
    intro k _
    ring

theorem J_nonnegative : ∀ q i j, 0 ≤ J q i j := by
  intro q i
  fin_cases q <;> fin_cases i <;> decide +kernel

theorem R_nonnegative (i j : Fin 6) : 0 ≤ R i j := by
  have hB (i : Fin 4) (j : Fin 6) : 0 ≤ B i j := (axialPair_certificate i j).1
  have hmul (q : Fin 5) (i : Fin 4) (j : Fin 6) : 0 ≤ (J q * B) i j := by
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (J_nonnegative q i k) (hB k j)
  have hext (q : Fin 5) (i j : Fin 6) : 0 ≤ extend (J q * B) i j := by
    unfold extend
    split
    · exact hmul _ _ _
    · exact le_rfl
  have ht : ∀ q, 0 ≤ detuningThreshold q := by decide +kernel
  have hd : 0 ≤ diskWidth := by decide +kernel
  have hl : ∀ k, 0 ≤ lowDiskWeight k := by decide +kernel
  unfold R
  apply add_nonneg
  · apply mul_nonneg (by norm_num)
    apply Finset.sum_nonneg
    intro q _
    apply mul_nonneg
    · exact div_nonneg (add_nonneg (hext q i j) (hext q j i)) (by norm_num)
    · exact add_nonneg (inv_nonneg.mpr (ht q)) (inv_nonneg.mpr hd)
  · apply div_nonneg _ (sq_nonneg _)
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
    apply Finset.sum_nonneg
    intro k _
    exact mul_nonneg (mul_nonneg (hB k i) (hl k)) (hB k j)

theorem rx_certificate : ∀ i, (R *ᵥ testVector) i < rxUpper i := by
  decide +kernel

theorem gap_margin_certificate : ∀ i, 0 < testVector i ∧
    rxUpper i + testVector i/500 < gap i * testVector i := by
  decide +kernel

end PeriodicAcoustic.Class59
