import PeriodicAcoustic.Class24StretchedPhaseGap

/-! The tilted stretch compares physical shift lengths with their
original Euclidean lengths uniformly down to the weakest scale. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class24

def phaseEuclideanLength (x : Phase) : ℝ :=
  Real.sqrt (∑ i, x i^2)

private theorem norm_phase_le_euclideanLength (x : Phase) : ‖x‖ ≤ phaseEuclideanLength x := by
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  rw [Real.norm_eq_abs]
  have h : x i^2 ≤ ∑ j, x j^2 := Finset.single_le_sum
    (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  exact (Real.le_sqrt (abs_nonneg _) (Finset.sum_nonneg fun j _ => sq_nonneg (x j))).mpr
    (by simpa only [sq_abs] using h)

private theorem phaseEuclideanLength_le_two_mul_norm (x : Phase) :
    phaseEuclideanLength x ≤ 2*‖x‖ := by
  apply (Real.sqrt_le_left (by positivity)).mpr
  have hcoord (i : Fin 3) : (x i)^2 ≤ ‖x‖^2 := by
    have h := (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mp (le_rfl : ‖x‖ ≤ ‖x‖) i
    rw [Real.norm_eq_abs] at h
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  calc
    _ ≤ ∑ _ : Fin 3, ‖x‖^2 := Finset.sum_le_sum fun i _ => hcoord i
    _ = 3*‖x‖^2 := by simp
    _ ≤ _ := by nlinarith only [sq_nonneg ‖x‖]

theorem exists_stretchedTiltedMomentum_euclidean_comparison (β : Fin 2 → ℝ) :
    ∃ C ≥ (1 : ℝ), ∀ (δ : ℝ) (d x : Phase),
      0 < δ → (∀ i, δ ≤ d i) → (∀ i, d i ≤ 1) →
      δ*phaseEuclideanLength x ≤ C*phaseEuclideanLength (stretchedTiltedMomentum 1 d β x) ∧
        phaseEuclideanLength (stretchedTiltedMomentum 1 d β x) ≤ C*phaseEuclideanLength x := by
  let K : ℝ := 1+|β 0|+|β 1|
  have hK : 1 ≤ K := by dsimp only [K]; linarith only [abs_nonneg (β 0),abs_nonneg (β 1)]
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  refine ⟨2*K,by linarith only [hK],fun δ d x hδ hd hd₁ => ?_⟩
  let y := stretchedTiltedMomentum 1 d β x
  let v (i : Fin 3) := d i*x i
  have hy0 : y 0 = v 0+β 0*v 1+β 1*v 2 := by
    have h := congrFun (stretchedTiltedMomentum_apply 1 d β x) 0
    simpa [y,v,Fin.sum_univ_two,add_assoc] using h
  have hy1 : y 1 = v 1 := by
    have h := congrFun (stretchedTiltedMomentum_apply 1 d β x) 1
    simpa [y,v] using h
  have hy2 : y 2 = v 2 := by
    have h := congrFun (stretchedTiltedMomentum_apply 1 d β x) 2
    simpa [y,v] using h
  have hV (i : Fin 3) : |v i| ≤ ‖x‖ := by
    have hi : |x i| ≤ ‖x‖ := by
      simpa only [Real.norm_eq_abs] using
        (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mp (le_rfl : ‖x‖ ≤ ‖x‖) i
    have hd₀ : 0 ≤ d i := hδ.le.trans (hd i)
    simpa only [v,abs_mul,abs_of_nonneg hd₀,one_mul] using mul_le_mul (hd₁ i) hi (abs_nonneg _) zero_le_one
  have hY (i : Fin 3) : |y i| ≤ ‖y‖ := by
    simpa only [Real.norm_eq_abs] using
      (pi_norm_le_iff_of_nonneg (norm_nonneg y)).mp (le_rfl : ‖y‖ ≤ ‖y‖) i
  have hUpper : ‖y‖ ≤ K*‖x‖ := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hK₀ (norm_nonneg _))).mpr
    intro i
    rw [Real.norm_eq_abs]
    fin_cases i
    · change |y 0| ≤ K*‖x‖
      calc
        _ = |v 0+β 0*v 1+β 1*v 2| := by rw [hy0]
        _ ≤ |v 0|+|β 0| * |v 1|+|β 1| * |v 2| := by
          simpa only [abs_mul] using (abs_add_le (v 0+β 0*v 1) (β 1*v 2)).trans
            (add_le_add (abs_add_le (v 0) (β 0*v 1)) le_rfl)
        _ ≤ ‖x‖+|β 0| * ‖x‖+|β 1| * ‖x‖ := add_le_add
          (add_le_add (hV 0) (mul_le_mul_of_nonneg_left (hV 1) (abs_nonneg _)))
          (mul_le_mul_of_nonneg_left (hV 2) (abs_nonneg _))
        _ = _ := by dsimp only [K]; ring
    · change |y 1| ≤ K*‖x‖
      rw [hy1]
      exact (hV 1).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hK (norm_nonneg x))
    · change |y 2| ≤ K*‖x‖
      rw [hy2]
      exact (hV 2).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hK (norm_nonneg x))
  have hv0 : v 0 = y 0-(β 0*y 1+β 1*y 2) := by
    rw [hy0,hy1,hy2]
    ring
  have hReverse (i : Fin 3) : |v i| ≤ K*‖y‖ := by
    fin_cases i
    · change |v 0| ≤ K*‖y‖
      calc
        _ = |y 0-(β 0*y 1+β 1*y 2)| := by rw [hv0]
        _ ≤ |y 0|+(|β 0| * |y 1|+|β 1| * |y 2|) := by
          have hs : |y 0-(β 0*y 1+β 1*y 2)| ≤ |y 0|+|β 0*y 1+β 1*y 2| := by
            simpa only [Real.norm_eq_abs] using norm_sub_le (y 0) (β 0*y 1+β 1*y 2)
          exact hs.trans (by
            simpa only [abs_mul] using add_le_add (le_rfl : |y 0| ≤ |y 0|) (abs_add_le (β 0*y 1) (β 1*y 2)))
        _ ≤ ‖y‖+(|β 0| * ‖y‖+|β 1| * ‖y‖) := add_le_add (hY 0)
          (add_le_add (mul_le_mul_of_nonneg_left (hY 1) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (hY 2) (abs_nonneg _)))
        _ = _ := by dsimp only [K]; ring
    · change |v 1| ≤ K*‖y‖
      rw [← hy1]
      exact (hY 1).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hK (norm_nonneg y))
    · change |v 2| ≤ K*‖y‖
      rw [← hy2]
      exact (hY 2).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hK (norm_nonneg y))
  have hLower : δ*‖x‖ ≤ K*‖y‖ := by
    rw [mul_comm δ]
    apply (le_div_iff₀ hδ).mp
    apply (pi_norm_le_iff_of_nonneg (div_nonneg (mul_nonneg hK₀ (norm_nonneg _)) hδ.le)).mpr
    intro i
    rw [Real.norm_eq_abs]
    apply (le_div_iff₀ hδ).mpr
    have hd₀ : 0 ≤ d i := hδ.le.trans (hd i)
    have hi := (mul_le_mul_of_nonneg_left (hd i) (abs_nonneg (x i))).trans
      (show |x i| * d i ≤ K*‖y‖ by
        simpa only [v,abs_mul,abs_of_nonneg hd₀,mul_comm (d i)] using hReverse i)
    exact hi
  constructor
  · calc
      _ ≤ δ*(2*‖x‖) := mul_le_mul_of_nonneg_left (phaseEuclideanLength_le_two_mul_norm x) hδ.le
      _ = 2*(δ*‖x‖) := by ring
      _ ≤ 2*(K*‖y‖) := mul_le_mul_of_nonneg_left hLower (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (norm_phase_le_euclideanLength y) (by positivity)
  · calc
      _ ≤ 2*‖y‖ := phaseEuclideanLength_le_two_mul_norm y
      _ ≤ 2*(K*‖x‖) := mul_le_mul_of_nonneg_left hUpper (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (norm_phase_le_euclideanLength x) (by positivity)

end PeriodicAcoustic.Class24
