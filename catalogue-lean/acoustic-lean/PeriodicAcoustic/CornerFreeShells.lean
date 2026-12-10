import PeriodicAcoustic.FreeShellComparison
import Mathlib.Data.Fin.VecNotation

/-! Exact free-shell gaps at the four real half-period phases used for the
contrast estimates in the low-energy catalogue. -/

noncomputable section

open scoped BigOperators
open Set

namespace PeriodicAcoustic

/-- One coordinate of the half-period momentum in units of π. -/
def halfPeriodComponent (m : Fin 4) (n : Index) (j : Fin 3) : ℤ :=
  2*n j + if j.val < m.val then 1 else 0

/-- At this phase the first `m` phase components are π and the rest are zero. -/
def halfPeriodPhase (m : Fin 4) : Phase :=
  fun j => if j.val < m.val then Real.pi else 0

def halfPeriodFreeLevel (m : Fin 4) (n : Index) : ℤ :=
  ∑ j, halfPeriodComponent m n j ^ 2

theorem halfPeriodPhase_abs_le (m : Fin 4) (j : Fin 3) : |halfPeriodPhase m j| ≤ Real.pi := by
  unfold halfPeriodPhase
  split <;> simp [abs_of_nonneg Real.pi_pos.le, Real.pi_pos.le]

theorem halfPeriod_modeWeight (m : Fin 4) (n : Index) :
    modeWeight (halfPeriodPhase m) n = Real.pi^2 * (halfPeriodFreeLevel m n : ℝ) := by
  unfold modeWeight halfPeriodFreeLevel
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [momentum, halfPeriodPhase, halfPeriodComponent]
  split_ifs <;> push_cast <;> ring

/-- The ordered pairs of free levels from the bottom, middle and upper
comparisons, in units of π². Each row lists the phases with zero, one, two,
and three shifted coordinates, respectively. -/
def cornerShellPair : Fin 3 → Fin 4 → ℤ × ℤ :=
  ![![(0,4), (1,5), (2,6), (3,11)],
    ![(8,12), (9,13), (10,14), (11,19)],
    ![(16,20), (17,21), (18,22), (19,27)]]

private def centredIndex (n : Fin 3 → Fin 7) : Index :=
  fun j => (n j : ℤ)-3

private theorem exists_centredIndex (n : Index) (hn : n ∈ modeCube 3) :
    ∃ t : Fin 3 → Fin 7, centredIndex t = n := by
  have hn' : ∀ j, -3 ≤ n j ∧ n j ≤ 3 := by
    simpa only [modeCube, Fintype.mem_piFinset, Finset.mem_Icc, Nat.cast_ofNat] using hn
  let t (j : Fin 3) : Fin 7 := ⟨(n j+3).toNat, by have := hn' j; omega⟩
  refine ⟨t,funext fun j => ?_⟩
  have hj := hn' j
  dsimp [centredIndex, t]
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem centredShellCheck :
    ∀ (r : Fin 3) (m : Fin 4) (n : Fin 3 → Fin 7),
      (cornerShellPair r m).1 < halfPeriodFreeLevel m (centredIndex n) →
      (cornerShellPair r m).2 ≤ halfPeriodFreeLevel m (centredIndex n) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem centredShellEndpointsPresent :
    ∀ (r : Fin 3) (m : Fin 4),
      (∃ n : Fin 3 → Fin 7, halfPeriodFreeLevel m (centredIndex n) = (cornerShellPair r m).1) ∧
      (∃ n : Fin 3 → Fin 7, halfPeriodFreeLevel m (centredIndex n) = (cornerShellPair r m).2) := by
  decide +kernel

/-- Both tabulated boundaries are attained by physical free Fourier modes. -/
theorem cornerShellPair_free_endpoints (r : Fin 3) (m : Fin 4) :
    (∃ n : Index, modeWeight (halfPeriodPhase m) n = Real.pi^2*((cornerShellPair r m).1 : ℝ)) ∧
    (∃ n : Index, modeWeight (halfPeriodPhase m) n = Real.pi^2*((cornerShellPair r m).2 : ℝ)) := by
  obtain ⟨⟨v,hv⟩,⟨w,hw⟩⟩ := centredShellEndpointsPresent r m
  exact ⟨⟨centredIndex v, by rw [halfPeriod_modeWeight,hv]⟩,
    ⟨centredIndex w, by rw [halfPeriod_modeWeight,hw]⟩⟩

private theorem cornerShellPair_upper_le (r : Fin 3) (m : Fin 4) :
    (cornerShellPair r m).2 ≤ 49 := by
  fin_cases r <;> fin_cases m <;> decide

/-- The listed open intervals between free weights contain no Fourier mode.
The check in the radius-three cube is exhaustive. Outside the cube the
Brillouin-zone lower bound is at least `49π²`. -/
theorem cornerShellPair_has_free_gap (r : Fin 3) (m : Fin 4) (n : Index)
    (hn : Real.pi^2 * ((cornerShellPair r m).1 : ℝ) < modeWeight (halfPeriodPhase m) n) :
    Real.pi^2 * ((cornerShellPair r m).2 : ℝ) ≤ modeWeight (halfPeriodPhase m) n := by
  by_cases hc : n ∈ modeCube 3
  · obtain ⟨t,rfl⟩ := exists_centredIndex n hc
    rw [halfPeriod_modeWeight] at hn ⊢
    have hpi : 0 < Real.pi^2 := by positivity
    have hh := lt_of_mul_lt_mul_left hn hpi.le
    exact mul_le_mul_of_nonneg_left
      (by exact_mod_cast centredShellCheck r m t (by exact_mod_cast hh)) hpi.le
  · have h := outside_modeCube_floor 3 (halfPeriodPhase m) (halfPeriodPhase_abs_le m) n hc
    have hbound : ((cornerShellPair r m).2 : ℝ) ≤ 49 := by
      exact_mod_cast cornerShellPair_upper_le r m
    calc
      _ ≤ Real.pi^2 * 49 := mul_le_mul_of_nonneg_left hbound (sq_nonneg _)
      _ = (2*Real.pi*((3 : ℕ) + (1/2 : ℝ)))^2 := by norm_num; ring
      _ ≤ _ := h

/-- The exact free-shell comparison at the listed half-period phase. -/
theorem omitted_between_cornerShellPair (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i j, A x i j = A x j i) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hell : RealElliptic A a) (hupper : ∀ x (z : Phase),
      (∑ i, ∑ j, A x i j * (z i*z j)) ≤ b * ∑ i, z i^2)
    (r : Fin 3) (m : Fin 4) {E : ℝ}
    (hEl : b*Real.pi^2*((cornerShellPair r m).1 : ℝ) < E)
    (hEr : E < a*Real.pi^2*((cornerShellPair r m).2 : ℝ)) :
    ¬ Present A (halfPeriodPhase m) E := by
  let S := (modeCube 3).filter (fun n => halfPeriodFreeLevel m n ≤ (cornerShellPair r m).1)
  let v := Real.pi^2*((cornerShellPair r m).1 : ℝ)
  let w := Real.pi^2*((cornerShellPair r m).2 : ℝ)
  have hs (n : Index) (hn : n ∈ S) : modeWeight (halfPeriodPhase m) n ≤ v := by
    rw [halfPeriod_modeWeight]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (Finset.mem_filter.mp hn).2) (sq_nonneg _)
  have htail (n : Index) (hn : n ∉ S) : w ≤ modeWeight (halfPeriodPhase m) n := by
    by_cases hc : n ∈ modeCube 3
    · apply cornerShellPair_has_free_gap
      rw [halfPeriod_modeWeight]
      have h : (cornerShellPair r m).1 < halfPeriodFreeLevel m n :=
        lt_of_not_ge (fun h => hn (Finset.mem_filter.mpr ⟨hc,h⟩))
      exact mul_lt_mul_of_pos_left (by exact_mod_cast h) (by positivity)
    · have h := outside_modeCube_floor 3 (halfPeriodPhase m) (halfPeriodPhase_abs_le m) n hc
      have hbound : ((cornerShellPair r m).2 : ℝ) ≤ 49 := by
        exact_mod_cast cornerShellPair_upper_le r m
      calc
        _ ≤ Real.pi^2 * 49 := mul_le_mul_of_nonneg_left hbound (sq_nonneg _)
        _ = (2*Real.pi*((3 : ℕ) + (1/2 : ℝ)))^2 := by norm_num; ring
        _ ≤ _ := h
  exact omitted_between_free_shells A hA hsym ha hb hell hupper _ S v w hs htail
    (by simpa only [v, mul_assoc] using hEl) (by simpa only [w, mul_assoc] using hEr)

end PeriodicAcoustic
