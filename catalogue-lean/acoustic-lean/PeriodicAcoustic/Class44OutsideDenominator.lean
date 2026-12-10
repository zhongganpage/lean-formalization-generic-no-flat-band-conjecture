import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The energy-uniform denominator bound outside the dangerous interval. -/

noncomputable section

namespace PeriodicAcoustic.Class44

/-- A shift of size at least pH cancels the factor H in the radius of
the interval around the possible equality of the squared momenta. -/
theorem squaredMomentumGap_ge_of_outsideChannel
    {q w D z H p : ℝ} (hH : 0 < H) (hD : 0 ≤ D) (hz : 0 ≤ z)
    (hw : p*H ≤ |w|) (hout : D*z/H ≤ |q+w/2|) :
    2*p*D*z ≤ |(q+w)^2-q^2| := by
  have h := mul_le_mul (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 2)) hout
    (div_nonneg (mul_nonneg hD hz) hH.le) (by positivity : 0 ≤ 2*|w|)
  calc
    2*p*D*z = (2*(p*H))*(D*z/H) := by field_simp [hH.ne']
    _ ≤ (2*|w|)*|q+w/2| := h
    _ = |(q+w)^2-q^2| := by
      rw [show (q+w)^2-q^2 = (2*w)*(q+w/2) by ring, abs_mul, abs_mul,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]

/-- The quotient used in the outside-channel commutator estimate is
uniform in energy and decays with the radius parameter. -/
theorem shellCommutator_div_le_of_outsideScale
    {E L a p D H M F : ℝ} (hL : 0 ≤ L) (hEL : 0 ≤ E+L)
    (ha : 0 < a) (hp : 0 < p) (hD : 0 < D)
    (hH : 0 ≤ H) (hM : 0 ≤ M) (hF : 0 ≤ F) :
    (2*L*H+2*Real.sqrt ((E+L)/a)*F*M)/(2*p*D*Real.sqrt (E+L+1)) ≤
      (2*L*H+2*F*M/Real.sqrt a)/(2*p*D) := by
  let z := Real.sqrt (E+L+1)
  have hz1 : 1 ≤ z := by
    simpa only [z, Real.sqrt_one] using Real.sqrt_le_sqrt (show 1 ≤ E+L+1 by linarith)
  have hz : 0 < z := zero_lt_one.trans_le hz1
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hgrad : Real.sqrt ((E+L)/a) ≤ z/Real.sqrt a := by
    rw [Real.sqrt_div hEL]
    exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) hsa.le
  have hnum :
      2*L*H+2*Real.sqrt ((E+L)/a)*F*M ≤ (2*L*H+2*F*M/Real.sqrt a)*z := by
    calc
      _ ≤ 2*L*H*z+2*(z/Real.sqrt a)*F*M := by
        apply add_le_add (le_mul_of_one_le_right (by positivity) hz1)
        gcongr
      _ = _ := by ring
  calc
    _ ≤ ((2*L*H+2*F*M/Real.sqrt a)*z)/(2*p*D*z) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ = _ := by field_simp [hp.ne', hD.ne', hz.ne']

end PeriodicAcoustic.Class44
