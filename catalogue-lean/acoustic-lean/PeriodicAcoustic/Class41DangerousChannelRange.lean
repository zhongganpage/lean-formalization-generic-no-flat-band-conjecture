import Mathlib.Analysis.Real.Sqrt

/-! The high-energy comparison for a dangerous channel uses only the
growth of the shift and the width supplied by the weak commutator. -/

namespace PeriodicAcoustic.Class41

/-- For sufficiently high energy compared with the square of the shift,
every dangerous channel fits within the uniformly positive optical region. -/
theorem dangerousChannel_quadratic_le_quarter
    {B D W N E L q w : ℝ} (hB : 0 < B) (hD : 0 ≤ D) (hW : 0 ≤ W) (hN : 0 < N)
    (hL : 0 ≤ L) (hEL : L+1 ≤ E)
    (hE : 4*B*W^2*N^2 ≤ E) (hDN : 8*D*Real.sqrt B ≤ N)
    (hw : |w| ≤ W*N) (hq : |q+w/2| ≤ D*Real.sqrt (E+L+1)/N) :
    q^2*B ≤ E/4 := by
  have hE0 : 0 ≤ E := by linarith
  have hBs : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB
  have hRoot : Real.sqrt (E+L+1) ≤ 2*Real.sqrt E := by
    rw [← Real.sqrt_sq (show 0 ≤ 2*Real.sqrt E by positivity)]
    apply Real.sqrt_le_sqrt
    rw [mul_pow,Real.sq_sqrt hE0]
    linarith
  have hRootW : 2*Real.sqrt B*W*N ≤ Real.sqrt E := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hE0]
    simpa only [mul_pow,Real.sq_sqrt hB.le,show (2 : ℝ)^2 = 4 by norm_num] using hE
  have hw2 : |w|/2 ≤ Real.sqrt E/(4*Real.sqrt B) := by
    apply (le_div_iff₀ (by positivity : 0 < 4*Real.sqrt B)).mpr
    calc
      _ = (2*Real.sqrt B)*|w| := by ring
      _ ≤ (2*Real.sqrt B)*(W*N) := mul_le_mul_of_nonneg_left hw (by positivity)
      _ ≤ Real.sqrt E := by simpa only [mul_assoc] using hRootW
  have hwidth : D*Real.sqrt (E+L+1)/N ≤ Real.sqrt E/(4*Real.sqrt B) := by
    calc
      _ ≤ D*(2*Real.sqrt E)/N :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRoot hD) hN.le
      _ ≤ _ := by
        apply (div_le_div_iff₀ hN (by positivity : 0 < 4*Real.sqrt B)).mpr
        calc
          _ = (8*D*Real.sqrt B)*Real.sqrt E := by ring
          _ ≤ N*Real.sqrt E := mul_le_mul_of_nonneg_right hDN (Real.sqrt_nonneg E)
          _ = _ := mul_comm _ _
  have habs : |q| ≤ Real.sqrt E/(2*Real.sqrt B) := by
    calc
      _ = |q+w/2-w/2| := by rw [add_sub_cancel_right]
      _ ≤ |q+w/2|+|w/2| := abs_sub _ _
      _ ≤ Real.sqrt E/(4*Real.sqrt B)+Real.sqrt E/(4*Real.sqrt B) := by
        rw [abs_div,abs_of_pos (show 0 < (2 : ℝ) by norm_num)]
        exact add_le_add (hq.trans hwidth) hw2
      _ = _ := by ring
  have hsquared :=
    (sq_le_sq₀ (abs_nonneg q) (show 0 ≤ Real.sqrt E/(2*Real.sqrt B) by positivity)).mpr habs
  rw [sq_abs] at hsquared
  calc
    _ ≤ (Real.sqrt E/(2*Real.sqrt B))^2*B := mul_le_mul_of_nonneg_right hsquared hB.le
    _ = E/4 := by
      rw [div_pow,mul_pow,Real.sq_sqrt hE0,Real.sq_sqrt hB.le]
      field_simp [hB.ne']
      all_goals ring

end PeriodicAcoustic.Class41
