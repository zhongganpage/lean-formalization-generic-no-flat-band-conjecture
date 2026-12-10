import PeriodicAcoustic.ScalarLeibniz
import PeriodicAcoustic.FormGraphShift

/-! Nearest-integer compensation replaces the growing covariant phase
shift by a bounded residual in the physical weak graph. -/

noncomputable section

open UnitAddTorus

namespace PeriodicAcoustic.Class45

attribute [local instance] circleHaarMeasureSpace

/-- The integer winding compensating the mean tilt in the fast direction. -/
def compensatingWinding (c : ℝ) (N : ℕ) : ℤ := round (-c*N)

theorem compensatingWinding_spec (c : ℝ) (N : ℕ) :
    |(compensatingWinding c N : ℝ)+c*N| ≤ 1/2 := by
  have h := abs_sub_round (-c*(N:ℝ))
  rw [abs_sub_comm] at h
  simpa only [compensatingWinding,neg_mul,sub_neg_eq_add] using h

/-- The change in transverse covariant phase after applying the last winding. -/
def compensatedPhaseShift (c : ℝ) (N : ℕ) (k r h : ℤ) : ℝ :=
  c*(2*Real.pi*((r+N*h : ℤ) : ℝ))+2*Real.pi*(k*h : ℤ)

theorem compensatedPhaseShift_eq (c : ℝ) (N : ℕ) (k r h : ℤ) :
    compensatedPhaseShift c N k r h =
      2*Real.pi*(c*r+h*(c*N+k)) := by
  simp only [compensatedPhaseShift,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  ring

/-- The residual phase is uniformly bounded in the first winding degree.
The estimate holds for any nearest integer satisfying the half-unit error. -/
theorem compensatedPhaseShift_abs_le (c : ℝ) (N : ℕ) {k : ℤ}
    (hk : |(k:ℝ)+c*N| ≤ 1/2) (r h : ℤ) :
    |compensatedPhaseShift c N k r h| ≤
      2*Real.pi*(|c| * |(r:ℝ)| + |(h:ℝ)| / 2) := by
  rw [compensatedPhaseShift_eq,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    |c*(r:ℝ)+(h:ℝ)*(c*N+(k:ℝ))| ≤
        |c*(r:ℝ)|+|(h:ℝ)*(c*N+(k:ℝ))| := abs_add_le _ _
    _ ≤ |c| * |(r:ℝ)| + |(h:ℝ)| / 2 := by
      rw [abs_mul,abs_mul,div_eq_mul_one_div,add_comm (c*(N:ℝ))]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hk (abs_nonneg _))

/-- The graph multiplication containing both fast carrier shifts. -/
def compensatedGraphTransfer (k l : Phase) (r s : ℤ) (u : formGraph k) : formGraph l :=
  formGraphShift k l (characterGraphMul k (![0,r,s]) u)

@[simp] theorem compensatedGraphTransfer_value (k l : Phase) (r s : ℤ) (u : formGraph k) :
    formGraphValue l (compensatedGraphTransfer k l r s u) =
      characterL2Mul ![0,r,s] (formGraphValue k u) := by
  rw [compensatedGraphTransfer,formGraphValue_shift,characterGraphMul_value]

/-- The last covariant derivative changes by precisely the compensated phase,
with the full character kept as a unitary multiplier. -/
theorem compensatedGraphTransfer_last_grad (k l : Phase) (r s : ℤ) (u : formGraph k) :
    formGraphGrad l 2 (compensatedGraphTransfer k l r s u) =
      characterL2Mul ![0,r,s] (formGraphGrad k 2 u) +
        ((l 2-k 2+2*Real.pi*s : ℝ) : ℂ) •
          characterL2Mul ![0,r,s] (formGraphValue k u) := by
  rw [compensatedGraphTransfer,formGraphGrad_shift,characterGraphMul_grad,
    characterGraphMul_value,add_assoc,← add_smul,← Complex.ofReal_add]
  congr 2
  exact congrArg (fun t : ℝ => (t : ℂ))
    (add_comm (2*Real.pi*(s:ℝ)) (l 2-k 2))

/-- Apply the phase identity to the true layered channel phases
η = b₂ + cq before and after the horizontal hop. -/
theorem compensatedGraphTransfer_layered_last_grad
    (c : ℝ) (N : ℕ) (K r h : ℤ) {k l : Phase} (u : formGraph k)
    (hphase : l 2-k 2 = c*(2*Real.pi*((r+N*h : ℤ) : ℝ))) :
    formGraphGrad l 2 (compensatedGraphTransfer k l (r+N*h) (K*h) u) =
      characterL2Mul ![0,r+N*h,K*h] (formGraphGrad k 2 u) +
        (compensatedPhaseShift c N K r h : ℂ) •
          characterL2Mul ![0,r+N*h,K*h] (formGraphValue k u) := by
  rw [compensatedGraphTransfer_last_grad,hphase,compensatedPhaseShift]

end PeriodicAcoustic.Class45

