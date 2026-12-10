import PeriodicAcoustic.Class49
import PeriodicAcoustic.CutoffCommutator

/-! Exact Fourier coefficients of the direct axial crossing at zero axial
and second-transverse phase. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class49

/-- The label conserved by either of the two second-harmonic shifts. -/
def secondHarmonicLabel (n : Index) : ℤ := 2*n 2-n 0

theorem secondHarmonicLabel_add (n : Index) :
    secondHarmonicLabel (n+g 2 0 1) = secondHarmonicLabel n := by
  change 2*(n 2+1)-(n 0+2) = 2*n 2-n 0
  ring

theorem secondHarmonicLabel_sub (n : Index) :
    secondHarmonicLabel (n-g 2 0 1) = secondHarmonicLabel n := by
  change 2*(n 2-1)-(n 0-2) = 2*n 2-n 0
  ring

private theorem secondHarmonic_coefficient :
    tensor.coefficient (g 2 0 1) 0 0 = (49/100 : ℂ) := by
  rw [show tensor.coefficient (g 2 0 1) 0 0 = weight 8 from coefficient_stored 8]
  apply Complex.ext
  · change (98 : ℝ)/200 = ((49 : ℂ)/100).re
    norm_num
  · change (0 : ℝ)/200 = ((49 : ℂ)/100).im
    norm_num

private theorem secondHarmonic_entry (i j : Fin 3) :
    tensor.coefficient (g 2 0 1) i j = if i = 0 ∧ j = 0 then (49/100 : ℂ) else 0 := by
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · subst i
    subst j
    simpa only [and_self,ite_true] using secondHarmonic_coefficient
  all_goals
    have hh : (g 2 0 1 : Index) ≠ 0 := by decide
    simp [TrigTensor.coefficient,tensor,hi,hj,hh]

/-- With zero axial phase, the actual weak-form entry of the direct edge
from axial label -1 to +1 equals a fixed real coefficient. -/
theorem realCrossing_blochEntry (k : Phase) (hk : k 0 = 0) (a m : ℤ) :
    tensor.blochEntry k (g 1 a (m+1)) (g (-1) a m) =
      ((-(49/100)*(4*Real.pi^2) : ℝ) : ℂ) := by
  have hsub : g 1 a (m+1)-g (-1) a m = g 2 0 1 := by
    funext i
    fin_cases i <;> simp [g,Pi.sub_apply]
  simp only [TrigTensor.blochEntry,hsub,secondHarmonic_entry,Fin.sum_univ_three]
  norm_num [momentum,hk,g,show (2 : Fin 3) ≠ 0 by decide]
  ring

/-- The divided crossing coefficient on the oriented shift
from `(-1,a,m)` to `(1,a,m+1)`. -/
def realCrossingDivisor (m : ℤ) : ℝ := -(49/100)/(2*(m : ℝ)+1)

private theorem crossing_integer_lower (m : ℤ) : (1 : ℝ) ≤ |2*(m : ℝ)+1| := by
  have hi : (1 : ℤ) ≤ |2*m+1| := by
    by_cases h : 0 ≤ 2*m+1
    · rw [abs_of_nonneg h]
      omega
    · rw [abs_of_neg (lt_of_not_ge h)]
      omega
  exact_mod_cast hi

theorem abs_realCrossingDivisor_le (m : ℤ) : |realCrossingDivisor m| ≤ 49/100 := by
  have h := crossing_integer_lower m
  unfold realCrossingDivisor
  rw [abs_div,abs_neg,abs_of_pos (by norm_num : (0 : ℝ) < 49/100)]
  exact (div_le_iff₀ (zero_lt_one.trans_le h)).mpr
    (by simpa using mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 49/100))

/-- Multiplying the divided coefficient by the transverse kinetic
difference gives exactly the original physical edge. -/
theorem realCrossingDivisor_eq_commutator_entry (k : Phase) (hk : k 0 = 0)
    (hk₂ : k 2 = 0) (a m : ℤ) :
    (((momentum k (g 1 a (m+1)) 2)^2 -
      (momentum k (g (-1) a m) 2)^2) * realCrossingDivisor m : ℝ) =
      (tensor.blochEntry k (g 1 a (m+1)) (g (-1) a m)).re := by
  rw [realCrossing_blochEntry k hk,Complex.ofReal_re]
  have hn : 2*(m : ℝ)+1 ≠ 0 := by
    intro hz
    have h := crossing_integer_lower m
    rw [hz,abs_zero] at h
    norm_num at h
  change ((2*Real.pi*(↑(m+1 : ℤ) : ℝ)+k 2)^2 -
    (2*Real.pi*(m : ℝ)+k 2)^2)*realCrossingDivisor m = _
  simp only [hk₂,add_zero,Int.cast_add,Int.cast_one,realCrossingDivisor]
  field_simp [hn]
  ring

end PeriodicAcoustic.Class49
