import PeriodicAcoustic.Class62HorizontalDetuning
import PeriodicAcoustic.Class62PreliminaryCertificate

/-! Class 65 horizontal phase selection and exact parameters of
the two signed high-energy comparisons. -/

open Set

namespace PeriodicAcoustic.Class65

open Class62

inductive DetuningRegime
  | pointSix
  | pointSeven
  deriving DecidableEq

namespace DetuningRegime

def theta : DetuningRegime → ℚ
  | .pointSix => 3/5
  | .pointSeven => 7/10

def upperMargin : DetuningRegime → ℕ
  | .pointSix => 8
  | .pointSeven => 15

def lowerMargin : DetuningRegime → ℕ
  | .pointSix => 4
  | .pointSeven => 12

def strip : DetuningRegime → ℕ
  | .pointSix => 10
  | .pointSeven => 11

/-- A horizontal square must avoid the interval from e−lowerOffset to e+upperMargin. -/
def lowerOffset (p : DetuningRegime) : ℕ := p.strip^2+p.lowerMargin

def width (p : DetuningRegime) : ℕ := p.lowerOffset+p.upperMargin

def uniformCutoff : DetuningRegime → ℕ
  | .pointSix => 12593
  | .pointSeven => 21964

def grid (p : DetuningRegime) : DetuningGrid :=
  ⟨(match p with | .pointSix => 47 | .pointSeven => 48), p.strip, p.lowerOffset⟩

/-- Gap for the exact free vertical row equation. -/
def verticalGap (p : DetuningRegime) (r : ℤ) : ℕ :=
  min (p.upperMargin+r.natAbs^2) (p.lowerOffset-r.natAbs^2)

def removedCrossing (p : DetuningRegime) : ℚ :=
  (49/100)*(3/4+p.theta^2)/p.theta

def removedCrossingTenThousand : DetuningRegime → ℕ
  | .pointSix => 9065
  | .pointSeven => 8680

theorem removedCrossing_exact (p : DetuningRegime) :
    p.removedCrossing = (p.removedCrossingTenThousand : ℚ)/10000 := by
  cases p <;> decide +kernel

theorem width_exact :
    pointSix.width = 112 ∧ pointSeven.width = 148 := by decide +kernel

theorem cutoffThreshold_exact :
    ((pointSix.width : ℝ)+1/4)^2-pointSix.upperMargin = 201473/16 ∧
      ((pointSeven.width : ℝ)+1/4)^2-pointSeven.upperMargin = 351409/16 := by
  norm_num [width, lowerOffset, lowerMargin, strip, upperMargin]

theorem cutoffThreshold_lt_uniformCutoff (p : DetuningRegime) :
    ((p.width : ℝ)+1/4)^2-p.upperMargin < p.uniformCutoff := by
  cases p
  · rw [cutoffThreshold_exact.1]
    norm_num [uniformCutoff]
  · rw [cutoffThreshold_exact.2]
    norm_num [uniformCutoff]

theorem width_cast (p : DetuningRegime) :
    (p.width : ℝ) = (p.lowerOffset : ℝ)+(p.upperMargin : ℝ) := by
  simp [width]

theorem exists_horizontalPhase (p : DetuningRegime) {e : ℝ}
    (he : (p.uniformCutoff : ℝ) ≤ e) :
    ∃ β ∈ Ioc (0 : ℝ) 1, HorizontalSquaresAvoid e p.lowerOffset p.upperMargin β := by
  apply exists_phase_avoids_horizontalSquares_of_cutoff
  · rw [← width_cast]
    cases p <;> norm_num [width_exact.1, width_exact.2]
  · rw [← width_cast]
    exact (cutoffThreshold_lt_uniformCutoff p).trans_le he

/-- In the smaller-imaginary-phase row, every energy at or above 12593
admits a real horizontal phase avoiding the required exact interval. -/
theorem exists_horizontalPhase_12593 {e : ℝ} (he : 12593 ≤ e) :
    ∃ β ∈ Ioc (0 : ℝ) 1, HorizontalSquaresAvoid e 104 8 β :=
  exists_horizontalPhase pointSix he

/-- The disconnected windows for either row satisfy the exact arc test. -/
theorem exists_horizontalPhase_iff_arcGap (p : DetuningRegime) {e : ℝ}
    (he : (p.lowerOffset : ℝ) < e) :
    (∃ β ∈ Ioc (0 : ℝ) 1, HorizontalSquaresAvoid e p.lowerOffset p.upperMargin β) ↔
      let s := squareBandRadiusSum p.lowerOffset p.upperMargin e
      (p.width : ℝ)/s < 1-phaseIntegerDistance s := by
  simp only [width_cast]
  exact exists_phase_avoids_horizontalSquares_iff_arcGap _ _ _ he (by positivity)

theorem verticalGap_pos (p : DetuningRegime) {r : ℤ} (hr : r.natAbs ≤ p.strip) :
    0 < p.verticalGap r := by
  rw [verticalGap, lt_min_iff]
  have hm : 0 < p.upperMargin ∧ 0 < p.lowerMargin := by cases p <;> decide +kernel
  have hsq : r.natAbs^2 ≤ p.strip^2 := Nat.pow_le_pow_left hr 2
  constructor
  · omega
  · unfold lowerOffset
    omega

theorem verticalGap_cast (p : DetuningRegime) {r : ℤ} (hr : r.natAbs ≤ p.strip) :
    (p.verticalGap r : ℝ) =
      min ((p.upperMargin : ℝ)+(r : ℝ)^2) ((p.lowerOffset : ℝ)-(r : ℝ)^2) := by
  have hsq : r.natAbs^2 ≤ p.lowerOffset := (Nat.pow_le_pow_left hr 2).trans (by
    unfold lowerOffset
    omega)
  simp only [verticalGap, Nat.cast_min, Nat.cast_add, Nat.cast_pow, Nat.cast_natAbs,
    Int.cast_abs, sq_abs, Nat.cast_sub hsq]

theorem verticalGap_le_freeRow (p : DetuningRegime) {e β : ℝ}
    (hβ : HorizontalSquaresAvoid e p.lowerOffset p.upperMargin β)
    (m r : ℤ) (hr : r.natAbs ≤ p.strip) :
    (p.verticalGap r : ℝ) ≤ |((m : ℝ)+β)^2+(r : ℝ)^2-e| := by
  rw [verticalGap_cast p hr]
  exact free_verticalRow_gap_of_horizontalSquaresAvoid hβ m r

end DetuningRegime
end PeriodicAcoustic.Class65
