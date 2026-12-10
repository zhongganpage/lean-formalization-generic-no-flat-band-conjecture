import PeriodicAcoustic.Class38DegreeTwoBridge
import PeriodicAcoustic.DirectionProjection

/-! Orthogonal trace and the physical operator norm of the degree-two bridge. -/

noncomputable section

open Set UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class38

open Class37 Class43

attribute [local instance] circleHaarMeasureSpace

/-- The physical trace retaining precisely the two axial bridge labels. -/
def degreeTwoAxialBridgeTrace : CellL2 →L[ℂ] CellL2 :=
  labelL2Projection (fun n => if n 0 = -1 ∨ n 0 = 1 then 1 else 0) 1

theorem degreeTwoAxialBridgeTrace_coeff (f : CellL2) (n : Index) :
    mFourierCoeff (degreeTwoAxialBridgeTrace f) n =
      if n 0 = -1 ∨ n 0 = 1 then mFourierCoeff f n else 0 := by
  rw [degreeTwoAxialBridgeTrace,labelL2Projection_coeff]
  split_ifs <;> simp_all

theorem degreeTwoAxialBridgeTrace_norm_le : ‖degreeTwoAxialBridgeTrace‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul]
  exact Submodule.norm_starProjection_apply_le _ _

theorem degreeTwoAxialBridgeTrace_adjoint : degreeTwoAxialBridgeTrace.adjoint = degreeTwoAxialBridgeTrace :=
  isSelfAdjoint_starProjection _

theorem degreeTwoAxialBridgeTrace_eq_sum : degreeTwoAxialBridgeTrace =
    axialL2Projection 1 + axialL2Projection (-1) := by
  apply ContinuousLinearMap.ext
  intro f
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  rw [mFourierBasis_repr,mFourierBasis_repr,degreeTwoAxialBridgeTrace_coeff,add_apply,
    ← coefficientCLM_apply n (axialL2Projection 1 f + axialL2Projection (-1) f),map_add,
    coefficientCLM_apply,coefficientCLM_apply,axialL2Projection_coeff,axialL2Projection_coeff]
  by_cases h : n 0 = 1
  · simp [h]
  · by_cases h' : n 0 = -1 <;> simp [h,h']

theorem axialL2Projection_orthogonal {r m : ℤ} (hrm : r ≠ m) (f : CellL2) :
    axialL2Projection r (axialL2Projection m f) = 0 := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  rw [mFourierBasis_repr,mFourierBasis_repr,axialL2Projection_coeff,axialL2Projection_coeff,
    ← coefficientCLM_apply n (0 : CellL2),map_zero]
  by_cases h : n 0 = r
  · rw [ite_eq_left h,ite_eq_right (h ▸ hrm)]
  · rw [ite_eq_right h]

/-- Both inputs and outputs of the physical bridge are localized to the
two retained labels. -/
theorem degreeTwoAxialBridge_trace_comp (α : Cell → ℝ) (hα : Continuous α) (τ : ℝ) :
    degreeTwoAxialBridgeTrace.comp ((degreeTwoAxialBridge α hα τ).comp degreeTwoAxialBridgeTrace) =
      degreeTwoAxialBridge α hα τ := by
  rw [degreeTwoAxialBridgeTrace_eq_sum]
  apply ContinuousLinearMap.ext
  intro f
  simp only [degreeTwoAxialBridge,ContinuousLinearMap.comp_apply,add_apply,smul_apply,map_add,map_smul,
    axialL2Projection_idempotent,axialL2Projection_orthogonal (by decide : (1 : ℤ) ≠ -1),
    axialL2Projection_orthogonal (by decide : (-1 : ℤ) ≠ 1),map_zero,add_zero,zero_add,← smul_add]
  congr 1
  exact add_comm _ _

theorem axialPair_normSq (f g : CellL2) :
    ‖axialL2Projection 1 f + axialL2Projection (-1) g‖^2 =
      ‖axialL2Projection 1 f‖^2 + ‖axialL2Projection (-1) g‖^2 := by
  have h : inner ℂ (axialL2Projection 1 f) (axialL2Projection (-1) g) = 0 := by
    rw [axialL2Projection_inner,axialL2Projection_orthogonal (by decide : (1 : ℤ) ≠ -1),inner_zero_right]
  simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h

/-- Because the two outputs and the two inputs are orthogonal, the bridge
does not incur a factor of two in its physical norm bound. -/
theorem degreeTwoAxialBridge_opNorm_le (α : Cell → ℝ) (hα : Continuous α) (τ : ℝ) :
    ‖degreeTwoAxialBridge α hα τ‖ ≤ ((2*Real.pi)^2+τ^2)*‖axialProfileMultiplier α hα‖ := by
  let T := axialProfileMultiplier α hα
  let C := (2*Real.pi)^2+τ^2
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (norm_nonneg T))
  intro f
  have hp := (axialL2Projection_norm_le 1 (T (axialL2Projection (-1) f))).trans
    (T.le_opNorm (axialL2Projection (-1) f))
  have hm := (axialL2Projection_norm_le (-1) (T (axialL2Projection 1 f))).trans
    (T.le_opNorm (axialL2Projection 1 f))
  have hsum : ‖axialL2Projection 1 (T (axialL2Projection (-1) f)) +
    axialL2Projection (-1) (T (axialL2Projection 1 f))‖ ≤ ‖T‖*‖f‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    rw [axialPair_normSq,mul_pow]
    calc
      _ ≤ (‖T‖*‖axialL2Projection (-1) f‖)^2 + (‖T‖*‖axialL2Projection 1 f‖)^2 :=
        add_le_add (pow_le_pow_left₀ (norm_nonneg _) hp 2) (pow_le_pow_left₀ (norm_nonneg _) hm 2)
      _ = ‖T‖^2*‖degreeTwoAxialBridgeTrace f‖^2 := by
        rw [degreeTwoAxialBridgeTrace_eq_sum,add_apply,axialPair_normSq,mul_pow,mul_pow]
        ring
      _ ≤ ‖T‖^2*‖f‖^2 := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        have hf := degreeTwoAxialBridgeTrace.le_opNorm f
        have htrace := hf.trans (mul_le_mul_of_nonneg_right degreeTwoAxialBridgeTrace_norm_le (norm_nonneg f))
        rw [one_mul] at htrace
        exact pow_le_pow_left₀ (norm_nonneg _) htrace 2
  change ‖(-((C : ℝ) : ℂ)) • (axialL2Projection 1 (T (axialL2Projection (-1) f)) +
    axialL2Projection (-1) (T (axialL2Projection 1 f)))‖ ≤ C*‖T‖*‖f‖
  rw [norm_smul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hC,mul_assoc]
  exact mul_le_mul_of_nonneg_left hsum hC

end PeriodicAcoustic.Class38
