import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic

/-! The transmission index bound in terms of the actual off-diagonal impedance block. -/

noncomputable section

open scoped InnerProductSpace

namespace PeriodicAcoustic.Remark126

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def transmissionTest (C : H →L[ℂ] H) (w : ℂ) : H →L[ℂ] H :=
  w • C + star (w • C) + ((1+‖w‖^2 : ℝ) : ℂ) • (C * star C)

def reflectionElimination (L C : H →L[ℂ] H) (w : ℂ) : H →L[ℂ] H :=
  Ring.inverse (1+w • C) * L

theorem transmissionPivot_isUnit (C : H →L[ℂ] H) (w : ℂ) (hC : ‖C‖ ≤ 1) (hw : ‖w‖ < 1) :
    IsUnit (1+w • C) := by
  have hh : ‖-(w • C)‖ < 1 := by
    rw [norm_neg, norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg w) hC).trans_lt hw
  simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one hh

theorem transmission_congruence (L C : H →L[ℂ] H) (w : ℂ)
    (hrow : L * star L + C * star C = 1) (hpivot : IsUnit (1+w • C)) :
    let Q : H →L[ℂ] H := 1+w • C
    let K := reflectionElimination L C w
    transmissionTest C w = Q * (1-K * star K) * star Q := by
  dsimp only
  let Q : H →L[ℂ] H := 1+w • C
  let K := reflectionElimination L C w
  have hQK : Q*K = L := by
    change Q * (Ring.inverse Q * L) = L
    rw [← mul_assoc,Ring.mul_inverse_cancel _ hpivot,one_mul]
  have hh : (w • C) * star (w • C) = ((‖w‖^2 : ℝ) : ℂ) • (C * star C) := by
    rw [star_smul,smul_mul_assoc,mul_smul_comm,smul_smul]
    congr 1
    exact Complex.mul_conj w |>.trans (by rw [Complex.sq_norm])
  change transmissionTest C w = Q * (1-K*star K) * star Q
  calc
    transmissionTest C w = (1+w • C)*star (1+w • C) - L*star L := by
      unfold transmissionTest
      simp only [star_add,star_one,add_mul,mul_add,mul_one,one_mul,hh]
      rw [show ((1+‖w‖^2 : ℝ) : ℂ) = 1 + ((‖w‖^2 : ℝ) : ℂ) by push_cast; rfl,
        add_smul,one_smul,← hrow]
      abel
    _ = Q*(1-K*star K)*star Q := by
      change Q*star Q-L*star L = Q*(1-K*star K)*star Q
      rw [← hQK,star_mul]
      noncomm_ring

private theorem quadratic_congr (Q K : H →L[ℂ] H) (y : H) :
    (inner ℂ y ((Q * (1-K * star K) * star Q) y)).re =
      ‖star Q y‖^2 - ‖star K (star Q y)‖^2 := by
  have hmove (A : H →L[ℂ] H) (u v : H) : inner ℂ u (A v) = inner ℂ (star A u) v :=
    (A.adjoint_inner_left v u).symm
  simp only [mul_apply_eq_comp,sub_apply,one_apply_eq_self]
  rw [hmove Q,inner_sub_right,hmove K,Complex.sub_re]
  have hreal (x : H) : (inner ℂ x x).re = ‖x‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
  rw [hreal,hreal]

private theorem norm_le_adjoint_of_neutral (K : H →L[ℂ] H) (x : H) (hx : ‖K x‖ = ‖x‖) :
    ‖K x‖ ≤ ‖star K (K x)‖ := by
  by_cases hzero : x = 0
  · simp [hzero]
  have h := norm_inner_le_norm (𝕜 := ℂ) x (star K (K x))
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K, norm_pow] at h
  change ‖((‖K x‖ : ℝ) : ℂ)‖ ^ 2 ≤ ‖x‖ * ‖star K (K x)‖ at h
  rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), hx] at h
  rw [hx]
  exact le_of_mul_le_mul_left (by simpa only [pow_two] using h) (norm_pos_iff.mpr hzero)

/-- The bound applies to every neutral trace space, including the flat-branch selection at unit phase. -/
theorem transmission_finrank_le {V : Type*} [AddCommGroup V] [Module ℂ V]
    (L C : H →L[ℂ] H) (w : ℂ)
    (hrow : L * star L + C * star C = 1) (hpivot : IsUnit (1+w • C))
    (α : V →ₗ[ℂ] H) (hα : Function.Injective α)
    (hneut : ∀ v, ‖reflectionElimination L C w (α v)‖ = ‖α v‖)
    (W : Submodule ℂ H) [Module.Finite ℂ W]
    (hpositive : ∀ y ∈ Wᗮ, y ≠ 0 → 0 < (inner ℂ y (transmissionTest C w y)).re) :
    Module.finrank ℂ V ≤ Module.finrank ℂ W := by
  let Q : H →L[ℂ] H := 1+w • C
  let K := reflectionElimination L C w
  let Y : H →L[ℂ] H := Ring.inverse (star Q) * K
  have hstar : IsUnit (star Q) := hpivot.star
  have hQY : star Q * Y = K := by
    unfold Y
    rw [← mul_assoc,Ring.mul_inverse_cancel _ hstar,one_mul]
  have hQY' (x : H) : star Q (Y x) = K x :=
    congrArg (fun F : H →L[ℂ] H => F x) hQY
  let J := W.orthogonalProjectionOnto.toLinearMap.comp (Y.toLinearMap.comp α)
  have hJ : Function.Injective J := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro v hv
    have hz : W.orthogonalProjectionOnto (Y (α v)) = 0 := hv
    have horth := Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hz
    have hn : (inner ℂ (Y (α v)) (transmissionTest C w (Y (α v)))).re ≤ 0 := by
      rw [transmission_congruence L C w hrow hpivot,quadratic_congr,hQY']
      have hnorm := norm_le_adjoint_of_neutral K (α v) (hneut v)
      nlinarith [norm_nonneg (K (α v)),norm_nonneg (star K (K (α v)))]
    have hy : Y (α v) = 0 := by
      by_contra! hne
      exact (not_lt_of_ge hn) (hpositive _ horth hne)
    have hk : K (α v) = 0 := by rw [← hQY',hy,map_zero]
    have ha := hneut v
    rw [show reflectionElimination L C w (α v) = 0 from hk,norm_zero,eq_comm,norm_eq_zero] at ha
    exact hα (by simpa only [map_zero] using ha)
  exact LinearMap.finrank_le_finrank_of_injective hJ

omit [CompleteSpace H] in
/-- Nonunit sewing forces neutral left reflection directly by the flux balance. -/
theorem sewing_neutral_of_balance (w : ℂ) (hmod : ‖w‖ ≠ 1) (aL aR bL bR : H)
    (ha : aR = -w • bL) (hb : bR = -w • aL)
    (hflux : ‖aL‖^2 + ‖aR‖^2 = ‖bL‖^2 + ‖bR‖^2) : ‖bL‖ = ‖aL‖ := by
  simp only [ha,hb,norm_smul,norm_neg,mul_pow] at hflux
  have he : (1-‖w‖^2)*(‖aL‖^2-‖bL‖^2) = 0 := by linear_combination hflux
  have hpow : 1-‖w‖^2 ≠ 0 := by
    intro he
    exact hmod (by nlinarith [norm_nonneg w])
  have hsq := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hpow)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq.symm


end PeriodicAcoustic.Remark126
