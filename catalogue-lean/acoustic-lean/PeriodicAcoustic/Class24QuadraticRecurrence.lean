import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic

/-! A quadratic stretched normal-form recurrence has a summable
generator budget even when the stage constants grow geometrically. -/

noncomputable section

namespace PeriodicAcoustic.Class24

theorem stretched_quadratic_recurrence_budget
    (u : ℕ → ℝ) (δ C B : ℝ) (hδ : 0 < δ) (hC : 0 < C) (hB : 1 ≤ B)
    (hu : ∀ j, 0 ≤ u j) (hSmall : C*B*(u 0/δ) ≤ 1/2)
    (hStep : ∀ j, u (j+1)/δ ≤ C*B^j*(u j/δ)^2) :
    let r := C*B*(u 0/δ)
    (∀ j, C*B^(j+1)*(u j/δ) ≤ r^((2 : ℕ)^j)) ∧
      Summable (fun j => u j/δ) ∧ (∑' j, u j/δ) ≤ 2*(u 0/δ) := by
  intro r
  let v (j : ℕ) := u j/δ
  let w (j : ℕ) := C*B^(j+1)*v j
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hv (j : ℕ) : 0 ≤ v j := div_nonneg (hu j) hδ.le
  have hw (j : ℕ) : 0 ≤ w j := mul_nonneg (mul_nonneg hC.le (pow_nonneg hB₀ _)) (hv j)
  have hr₀ : 0 ≤ r := mul_nonneg (mul_nonneg hC.le hB₀) (hv 0)
  have hr : r ≤ 1/2 := hSmall
  have hr₁ : r ≤ 1 := hr.trans (by norm_num)
  have hQuad (j : ℕ) : w (j+1) ≤ (w j)^2 := by
    change C*B^(j+1+1)*v (j+1) ≤ (C*B^(j+1)*v j)^2
    refine (mul_le_mul_of_nonneg_left (hStep j) (mul_nonneg hC.le (pow_nonneg hB₀ _))).trans_eq ?_
    simp only [pow_succ B (j+1),pow_succ B j]
    ring
  have hPoint (j : ℕ) : w j ≤ r^((2 : ℕ)^j) := by
    induction j with
    | zero => simp only [w,v,r,pow_zero,pow_one,zero_add,le_refl]
    | succ j ih =>
      calc
        _ ≤ (w j)^2 := hQuad j
        _ ≤ (r^((2 : ℕ)^j))^2 := pow_le_pow_left₀ (hw j) ih 2
        _ = _ := by rw [← pow_mul,pow_succ]
  have hTwo (j : ℕ) : j+1 ≤ (2 : ℕ)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      omega
  have hGeom (j : ℕ) : v j ≤ v 0*(1/2 : ℝ)^j := by
    have hCb : 0 < C*B := mul_pos hC (zero_lt_one.trans_le hB)
    have hScale : C*B ≤ C*B^(j+1) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ hB) hB₀) hC.le
    have hPow : r^((2 : ℕ)^j) ≤ r^(j+1) := by
      have h : (2 : ℕ)^j = (j+1)+((2 : ℕ)^j-(j+1)) := (Nat.add_sub_of_le (hTwo j)).symm
      rw [h,pow_add]
      exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hr₀ hr₁) (pow_nonneg hr₀ _)).trans_eq (mul_one _)
    apply (mul_le_mul_iff_of_pos_left hCb).mp
    calc
      C*B*v j ≤ w j := mul_le_mul_of_nonneg_right hScale (hv j)
      _ ≤ r^((2 : ℕ)^j) := hPoint j
      _ ≤ r^(j+1) := hPow
      _ ≤ (1/2 : ℝ)^j*r := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr₀ hr j) hr₀
      _ = C*B*(v 0*(1/2 : ℝ)^j) := by dsimp only [r,v]; ring
  have hGeo : Summable (fun j => v 0*(1/2 : ℝ)^j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hSum : Summable v := hGeo.of_nonneg_of_le hv hGeom
  refine ⟨hPoint,hSum,?_⟩
  calc
    ∑' j, v j ≤ ∑' j, v 0*(1/2 : ℝ)^j := hSum.tsum_le_tsum hGeom hGeo
    _ = 2*v 0 := by
      rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring

end PeriodicAcoustic.Class24
