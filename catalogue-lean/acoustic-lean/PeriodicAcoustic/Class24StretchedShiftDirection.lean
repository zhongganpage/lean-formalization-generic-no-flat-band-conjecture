import PeriodicAcoustic.Class24StretchedShiftLength

/-! The divisor of each nonzero stretched shift has the actual
positive stretched length and a unit Euclidean direction. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class24

theorem phaseEuclideanLength_smul (a : ℝ) (x : Phase) :
    phaseEuclideanLength (a • x) = |a| * phaseEuclideanLength x := by
  unfold phaseEuclideanLength
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

theorem phaseEuclideanLength_pos_of_ne_zero {x : Phase} (hx : x ≠ 0) :
    0 < phaseEuclideanLength x := by
  have h : ∃ i, x i ≠ 0 := by
    by_contra!
    exact hx (funext this)
  obtain ⟨i,hi⟩ := h
  exact Real.sqrt_pos.mpr ((sq_pos_of_ne_zero hi).trans_le
    (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)))

theorem stretchedTiltedMomentum_eq_smul_unit_scale
    (h : ℝ) (d : Phase) (β : Fin 2 → ℝ) (x : Phase) :
    stretchedTiltedMomentum h d β x = h • stretchedTiltedMomentum 1 d β x := by
  rw [stretchedTiltedMomentum_apply,stretchedTiltedMomentum_apply]
  funext i
  fin_cases i <;> simp [Pi.smul_apply,smul_eq_mul,mul_assoc]

theorem exists_stretchedTiltedMomentum_shift_direction
    (h δ : ℝ) (d : Phase) (β : Fin 2 → ℝ) (x : Phase)
    (hδ : 0 < δ) (hd : ∀ i, δ ≤ d i) (hd₁ : ∀ i, d i ≤ 1) (hx : x ≠ 0) :
    let a := phaseEuclideanLength (stretchedTiltedMomentum 1 d β x)
    0 < a ∧ ∃ u : Phase, phaseEuclideanLength u = 1 ∧
      stretchedTiltedMomentum h d β x = (h*a) • u := by
  let y := stretchedTiltedMomentum 1 d β x
  let a := phaseEuclideanLength y
  obtain ⟨C,hC,hComp⟩ := exists_stretchedTiltedMomentum_euclidean_comparison β
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have ha : 0 < a := by
    have hp := (mul_pos hδ (phaseEuclideanLength_pos_of_ne_zero hx)).trans_le (hComp δ d x hδ hd hd₁).1
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hCpos.le hn)) hp
  let u : Phase := a⁻¹ • y
  refine ⟨ha,u,?_ ,?_⟩
  · change phaseEuclideanLength (a⁻¹ • y) = 1
    rw [phaseEuclideanLength_smul,abs_of_nonneg (inv_nonneg.mpr ha.le)]
    change a⁻¹*a = 1
    exact inv_mul_cancel₀ ha.ne'
  · rw [stretchedTiltedMomentum_eq_smul_unit_scale]
    change h • y = (h*a) • (a⁻¹ • y)
    rw [smul_smul,mul_assoc,mul_inv_cancel₀ ha.ne',mul_one]

end PeriodicAcoustic.Class24
