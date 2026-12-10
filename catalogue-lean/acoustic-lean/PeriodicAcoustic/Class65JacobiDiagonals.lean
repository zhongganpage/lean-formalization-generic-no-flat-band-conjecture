import PeriodicAcoustic.Class65HorizontalPhase
import PeriodicAcoustic.Class63TailJacobiPivots

/-! Finite backward Jacobi bounds for the two Class 65 high-energy rows. -/

namespace PeriodicAcoustic.Class65

noncomputable section

def dividedAffineBarrier (n : ℕ) : ℝ := (119/100)*((n : ℝ)+1/2)-26/100

def dividedJacobiPivot (n k : ℕ) : ℝ :=
  2*Class63.tailJacobiPivot (((n : ℝ)+1/2)/2) k

def dividedJacobiStep (n : ℕ) (d : ℝ) : ℝ :=
  2*(n : ℝ)+1-((49/100)*(2*(n : ℝ)+3))^2/d

def dividedJacobiStepQ (n : ℕ) (d : ℚ) : ℚ :=
  2*(n : ℚ)+1-((49/100)*(2*(n : ℚ)+3))^2/d

theorem dividedJacobiStepQ_cast (n : ℕ) (d : ℚ) :
    (dividedJacobiStepQ n d : ℝ) = dividedJacobiStep n d := by
  norm_num [dividedJacobiStepQ, dividedJacobiStep]

theorem dividedJacobiStep_scale (n : ℕ) (d : ℝ) :
    dividedJacobiStep n (2*d) =
      2*(2*(((n : ℝ)+1/2)/2)-
        (Class63.tailJacobiEdge (((n : ℝ)+1/2)/2))^2/d) := by
  unfold dividedJacobiStep Class63.tailJacobiEdge
  by_cases hd : d = 0
  · rw [hd]
    simp
    ring
  · field_simp
    ring

theorem dividedJacobiPivot_succ (n k : ℕ) :
    dividedJacobiPivot n (k+1) = dividedJacobiStep n (dividedJacobiPivot (n+2) k) := by
  rw [dividedJacobiPivot, Class63.tailJacobiPivot, dividedJacobiPivot, dividedJacobiStep_scale]
  push_cast
  rw [show ((n : ℝ)+2+1/2)/2 = ((n : ℝ)+1/2)/2+1 by ring]

theorem dividedAffineBarrier_scale (n : ℕ) :
    dividedAffineBarrier n = 2*Class63.tailPivotBarrier (((n : ℝ)+1/2)/2) := by
  unfold dividedAffineBarrier Class63.tailPivotBarrier
  ring

theorem dividedAffineBarrier_pos (n : ℕ) : 0 < dividedAffineBarrier n := by
  unfold dividedAffineBarrier
  nlinarith only [show 0 ≤ (n : ℝ) by positivity]

theorem dividedJacobiPivot_ge_affine (n k : ℕ) (hn : 3 ≤ n) :
    dividedAffineBarrier n ≤ dividedJacobiPivot n k := by
  rw [dividedAffineBarrier_scale, dividedJacobiPivot]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Class63.tailJacobiPivot_ge_barrier k
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  linarith only [hnR]

theorem dividedJacobiStep_gt_affine {n : ℕ} (hn : 3 ≤ n) {d : ℝ}
    (hd : dividedAffineBarrier (n+2) ≤ d) :
    dividedAffineBarrier n < dividedJacobiStep n d := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : (7/4 : ℝ) ≤ ((n : ℝ)+1/2)/2 := by linarith only [hnR]
  have he : ((n : ℝ)+1/2)/2+1 = (((n+2 : ℕ) : ℝ)+1/2)/2 := by push_cast; ring
  have hbar : Class63.tailPivotBarrier (((n : ℝ)+1/2)/2+1) ≤ d/2 := by
    rw [dividedAffineBarrier_scale] at hd
    rw [he]
    linarith only [hd]
  rw [dividedAffineBarrier_scale, show d = 2*(d/2) by ring, dividedJacobiStep_scale]
  exact mul_lt_mul_of_pos_left (Class63.tailPivotBarrier_step hx hbar) (by norm_num)

theorem dividedJacobiStep_mono (n : ℕ) {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd : d₁ ≤ d₂) :
    dividedJacobiStep n d₁ ≤ dividedJacobiStep n d₂ := by
  unfold dividedJacobiStep
  exact sub_le_sub_left (div_le_div_of_nonneg_left (sq_nonneg _) hd₁ hd) _

/-- One unit of the integer recurrence is 10⁻⁸ in the divided form. -/
def affineTailGrid (n : ℕ) : ℤ := 119000000*(n : ℤ)+33500000

def jacobiGridStep (n : ℕ) (next : ℤ) : ℤ :=
  ⌊(100000000 : ℚ) * dividedJacobiStepQ n ((next : ℚ)/100000000)⌋

/-- Round each backward step down before using it as the next denominator. -/
def jacobiTailGrid (n : ℕ) : ℕ → ℤ
  | 0 => affineTailGrid n
  | k+1 => jacobiGridStep n (jacobiTailGrid (n+2) k)

theorem affineTailGrid_cast (n : ℕ) :
    (affineTailGrid n : ℝ)/100000000 = dividedAffineBarrier n := by
  unfold affineTailGrid dividedAffineBarrier
  push_cast
  ring

theorem jacobiGridStep_le (n : ℕ) (next : ℤ) :
    (jacobiGridStep n next : ℝ)/100000000 ≤ dividedJacobiStep n ((next : ℝ)/100000000) := by
  have h := Int.floor_le ((100000000 : ℚ) * dividedJacobiStepQ n ((next : ℚ)/100000000))
  change (jacobiGridStep n next : ℚ) ≤ _ at h
  have hR : (jacobiGridStep n next : ℝ) ≤
      (((100000000 : ℚ) * dividedJacobiStepQ n ((next : ℚ)/100000000)) : ℝ) := by
    exact_mod_cast h
  push_cast [dividedJacobiStepQ_cast] at hR
  exact (div_le_iff₀ (by norm_num)).mpr (by linarith only [hR])

theorem le_jacobiGridStep {n : ℕ} {next a : ℤ}
    (ha : (a : ℝ)/100000000 ≤ dividedJacobiStep n ((next : ℝ)/100000000)) :
    a ≤ jacobiGridStep n next := by
  unfold jacobiGridStep
  apply Int.le_floor.mpr
  have hR : (a : ℝ) ≤
      (((100000000 : ℚ) * dividedJacobiStepQ n ((next : ℚ)/100000000)) : ℝ) := by
    push_cast [dividedJacobiStepQ_cast]
    have h := (div_le_iff₀ (by norm_num : (0 : ℝ) < 100000000)).mp ha
    linarith only [h]
  exact_mod_cast hR

theorem affineTailGrid_le_jacobiTailGrid (n k : ℕ) (hn : 3 ≤ n) :
    affineTailGrid n ≤ jacobiTailGrid n k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    change affineTailGrid n ≤ jacobiGridStep n (jacobiTailGrid (n+2) k)
    apply le_jacobiGridStep
    rw [affineTailGrid_cast]
    apply (dividedJacobiStep_gt_affine hn ?_).le
    rw [← affineTailGrid_cast]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact_mod_cast ih (n+2) (by omega)

theorem jacobiTailGrid_cast_pos (n k : ℕ) (hn : 3 ≤ n) :
    0 < (jacobiTailGrid n k : ℝ)/100000000 := by
  refine (dividedAffineBarrier_pos n).trans_le ?_
  rw [← affineTailGrid_cast]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact_mod_cast affineTailGrid_le_jacobiTailGrid n k hn

/-- Every finite Dirichlet truncation reaching the affine terminal contains
the exact rounded lower bound at its initial row. -/
theorem jacobiTailGrid_le_dividedJacobiPivot (n k steps : ℕ) (hn : 3 ≤ n) (hs : k ≤ steps) :
    (jacobiTailGrid n k : ℝ)/100000000 ≤ dividedJacobiPivot n steps := by
  induction k generalizing n steps with
  | zero =>
    change (affineTailGrid n : ℝ)/100000000 ≤ _
    rw [affineTailGrid_cast]
    exact dividedJacobiPivot_ge_affine n steps hn
  | succ k ih =>
    cases steps with
    | zero => omega
    | succ steps =>
      rw [show dividedJacobiPivot n (steps+1) =
        dividedJacobiStep n (dividedJacobiPivot (n+2) steps) from dividedJacobiPivot_succ n steps]
      exact (jacobiGridStep_le n _).trans
        (dividedJacobiStep_mono n (jacobiTailGrid_cast_pos (n+2) k (by omega))
          (ih (n+2) steps (by omega) (by omega)))

theorem jacobiTailGrid_source_values :
    jacobiTailGrid 3 30 = 396415460 ∧ jacobiTailGrid 4 30 = 518781146 := by
  decide +kernel

namespace DetuningRegime

def traceThreeMilli : DetuningRegime → ℕ
  | .pointSix => 3964
  | .pointSeven => 3905

def traceFourMilli : DetuningRegime → ℕ
  | .pointSix => 5187
  | .pointSeven => 5095

def diagonalMilli (p : DetuningRegime) : Fin 5 → ℕ :=
  match p with
  | .pointSix => ![150,1160,171,700,40]
  | .pointSeven => ![150,1287,102,400,100]

def diagonal (p : DetuningRegime) (j : Fin 5) : ℝ := (p.diagonalMilli j : ℝ)/1000

theorem trace_bounds (p : DetuningRegime) (steps : ℕ) (hs : p = .pointSix → 30 ≤ steps) :
    (p.traceThreeMilli : ℝ)/1000 ≤ dividedJacobiPivot 3 steps ∧
      (p.traceFourMilli : ℝ)/1000 ≤ dividedJacobiPivot 4 steps := by
  cases p
  · have h3 := jacobiTailGrid_le_dividedJacobiPivot 3 30 steps (by norm_num) (hs rfl)
    have h4 := jacobiTailGrid_le_dividedJacobiPivot 4 30 steps (by norm_num) (hs rfl)
    rw [jacobiTailGrid_source_values.1] at h3
    rw [jacobiTailGrid_source_values.2] at h4
    constructor
    · exact (by norm_num [traceThreeMilli] : (3964 : ℝ)/1000 ≤ (396415460 : ℝ)/100000000).trans h3
    · exact (by norm_num [traceFourMilli] : (5187 : ℝ)/1000 ≤ (518781146 : ℝ)/100000000).trans h4
  · constructor
    · rw [show (pointSeven.traceThreeMilli : ℝ)/1000 = dividedAffineBarrier 3 by
        norm_num [traceThreeMilli, dividedAffineBarrier]]
      exact dividedJacobiPivot_ge_affine 3 steps (by norm_num)
    · rw [show (pointSeven.traceFourMilli : ℝ)/1000 = dividedAffineBarrier 4 by
        norm_num [traceFourMilli, dividedAffineBarrier]]
      exact dividedJacobiPivot_ge_affine 4 steps (by norm_num)

theorem diagonal_schur_bounds (p : DetuningRegime) :
    let d3 := (p.traceThreeMilli : ℝ)/1000-p.diagonal 3
    let d4 := (p.traceFourMilli : ℝ)/1000-p.diagonal 4
    p.diagonal 0 = 1-85/100 ∧
      0 < d3 ∧ 0 < d4 ∧
      p.diagonal 1 < 3-(245/100)^2/d3 ∧
      p.diagonal 2 < 5-(343/100)^2/d4-(147/100)^2/(85/100) := by
  have hSix : diagonalMilli .pointSix 2 = 171 ∧
      diagonalMilli .pointSix 3 = 700 ∧ diagonalMilli .pointSix 4 = 40 := by decide +kernel
  have hSeven : diagonalMilli .pointSeven 2 = 102 ∧
      diagonalMilli .pointSeven 3 = 400 ∧ diagonalMilli .pointSeven 4 = 100 := by decide +kernel
  cases p <;>
    simp only [traceThreeMilli, traceFourMilli, diagonal, hSix.1, hSix.2.1, hSix.2.2,
      hSeven.1, hSeven.2.1, hSeven.2.2] <;> norm_num [diagonalMilli]

end DetuningRegime
end
end PeriodicAcoustic.Class65
