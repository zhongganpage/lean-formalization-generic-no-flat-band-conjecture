import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Basic

/-! The normalized finite divisor is close to the derivative in the
unit stretched shift direction, with error proportional to the actual
semiclassical shift length. -/

noncomputable section

open Metric Set

namespace PeriodicAcoustic.Class24

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def normalizedShiftDifference (f : E → ℂ) (z q : E) (h : ℝ) : ℂ :=
  (f z-f (z-h • q))/((h*‖q‖ : ℝ) : ℂ)

theorem norm_normalizedShiftDifference_sub_directional_le
    (f : E → ℂ) (D : E → E →L[ℝ] ℂ) (U : Set E) (hU : Convex ℝ U)
    (hD : ∀ w ∈ U, HasFDerivWithinAt f (D w) U w)
    (z q : E) (h L : ℝ) (hh : 0 < h) (hL : 0 ≤ L) (hq : q ≠ 0)
    (hz : z ∈ U) (hs : z-h • q ∈ U)
    (hLip : ∀ w ∈ U, ‖D w-D z‖ ≤ L*‖w-z‖) :
    ‖normalizedShiftDifference f z q h-D z (‖q‖⁻¹ • q)‖ ≤ L*h*‖q‖ := by
  have hp : 0 < ‖q‖ := norm_pos_iff.mpr hq
  let ρ := h*‖q‖
  have hρ : 0 < ρ := mul_pos hh hp
  let V := U ∩ closedBall z ρ
  have hV : Convex ℝ V := hU.inter (convex_closedBall z ρ)
  have hzV : z ∈ V := ⟨hz,mem_closedBall_self hρ.le⟩
  have hsV : z-h • q ∈ V := by
    refine ⟨hs,?_⟩
    rw [mem_closedBall,dist_eq_norm,sub_sub_cancel_left,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos hh]
  have hDerivWithin (w : E) (hw : w ∈ V) : HasFDerivWithinAt f (D w) V w :=
    (hD w hw.1).mono inter_subset_left
  have hNear (w : E) (hw : w ∈ V) : ‖D w-D z‖ ≤ L*ρ := by
    refine (hLip w hw.1).trans (mul_le_mul_of_nonneg_left ?_ hL)
    simpa only [mem_closedBall,dist_eq_norm] using hw.2
  have hDiff := hV.norm_image_sub_le_of_norm_hasFDerivWithin_le' hDerivWithin hNear hsV hzV
  rw [sub_sub_cancel,norm_smul,Real.norm_eq_abs,abs_of_pos hh] at hDiff
  have he : normalizedShiftDifference f z q h-D z (‖q‖⁻¹ • q) =
      (f z-f (z-h • q)-D z (h • q))/((h*‖q‖ : ℝ) : ℂ) := by
    unfold normalizedShiftDifference
    simp only [map_smul,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_mul]
    have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
    have hqC : (‖q‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
    field_simp [hhC,hqC]
  rw [he,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ]
  refine (div_le_iff₀ hρ).mpr (hDiff.trans_eq ?_)
  dsimp only [ρ]
  ring

theorem norm_normalizedShiftDifference_sub_reference_directional_le
    (f : E → ℂ) (D : E → E →L[ℝ] ℂ) (U : Set E) (hU : Convex ℝ U)
    (hD : ∀ w ∈ U, HasFDerivWithinAt f (D w) U w)
    (z q : E) (h L ε : ℝ) (hh : 0 < h) (hL : 0 ≤ L) (hq : q ≠ 0)
    (hz : z ∈ U) (hs : z-h • q ∈ U)
    (hLip : ∀ w ∈ U, ‖D w-D z‖ ≤ L*‖w-z‖)
    (Dref : E →L[ℝ] ℂ) (hRef : ‖D z-Dref‖ ≤ ε) :
    ‖normalizedShiftDifference f z q h-Dref (‖q‖⁻¹ • q)‖ ≤ ε+L*h*‖q‖ := by
  let e : E := ‖q‖⁻¹ • q
  have hp : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have he : ‖e‖ = 1 := by
    simp only [e,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
    exact inv_mul_cancel₀ hp.ne'
  have hPart : ‖D z e-Dref e‖ ≤ ε := by
    change ‖(D z-Dref) e‖ ≤ ε
    exact ((D z-Dref).le_opNorm e).trans (by rw [he,mul_one]; exact hRef)
  calc
    _ = ‖(normalizedShiftDifference f z q h-D z e)+(D z e-Dref e)‖ := by congr 1; abel
    _ ≤ ‖normalizedShiftDifference f z q h-D z e‖+‖D z e-Dref e‖ := norm_add_le _ _
    _ ≤ L*h*‖q‖+ε := add_le_add
      (norm_normalizedShiftDifference_sub_directional_le f D U hU hD z q h L hh hL hq hz hs hLip) hPart
    _ = _ := add_comm _ _

end PeriodicAcoustic.Class24
