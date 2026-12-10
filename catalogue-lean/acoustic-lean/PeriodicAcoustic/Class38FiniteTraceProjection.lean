import PeriodicAcoustic.Class38PaddedShellProjection

/-! Orthogonal traces and assembled shell projections on an arbitrary finite
set of axial labels. The transverse part of each retained row is unrestricted. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class38

open Class31

attribute [local instance] circleHaarMeasureSpace

private theorem finiteTrace_ext {f g : CellL2} (h : ∀ n, mFourierCoeff f n = mFourierCoeff g n) : f = g := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simpa only [mFourierBasis_repr] using h n

private theorem finiteTrace_zero_coeff (n : Index) : mFourierCoeff (0 : CellL2) n = 0 := by
  rw [← coefficientCLM_apply,map_zero]

/-- Orthogonal physical trace on a finite set of axial labels. -/
def finiteAxialTrace (J : Finset ℤ) : CellL2 →L[ℂ] CellL2 :=
  ∑ r ∈ J, axialL2Projection r

theorem finiteAxialTrace_coeff (J : Finset ℤ) (f : CellL2) (n : Index) :
    mFourierCoeff (finiteAxialTrace J f) n = if n 0 ∈ J then mFourierCoeff f n else 0 := by
  rw [finiteAxialTrace,sum_apply,← coefficientCLM_apply,map_sum]
  simp [coefficientCLM_apply,axialL2Projection_coeff]

theorem finiteAxialTrace_adjoint (J : Finset ℤ) : (finiteAxialTrace J).adjoint = finiteAxialTrace J := by
  rw [finiteAxialTrace,map_sum]
  apply Finset.sum_congr rfl
  intro r _
  symm
  exact (ContinuousLinearMap.eq_adjoint_iff _ _).mpr (axialL2Projection_inner r)

theorem finiteAxialTrace_idempotent (J : Finset ℤ) (f : CellL2) :
    finiteAxialTrace J (finiteAxialTrace J f) = finiteAxialTrace J f := by
  apply finiteTrace_ext
  intro n
  simp only [finiteAxialTrace_coeff]
  split_ifs <;> rfl

theorem finiteAxialTrace_norm_le (J : Finset ℤ) : ‖finiteAxialTrace J‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← mass_eq_norm,← mass_eq_norm f,mass,mass]
  refine Summable.tsum_le_tsum ?_ (hasSum_sq_mFourierCoeff _).summable (hasSum_sq_mFourierCoeff _).summable
  intro n
  rw [finiteAxialTrace_coeff]
  split_ifs
  · exact le_rfl
  · simp

theorem axialL2Projection_finiteAxialTrace (J : Finset ℤ) (r : ℤ) (f : CellL2) :
    axialL2Projection r (finiteAxialTrace J f) = if r ∈ J then axialL2Projection r f else 0 := by
  apply finiteTrace_ext
  intro n
  rw [axialL2Projection_coeff,finiteAxialTrace_coeff]
  by_cases hj : r ∈ J <;> by_cases hn : n 0 = r <;> simp [axialL2Projection_coeff,hj,hn] <;>
    exact (finiteTrace_zero_coeff n).symm

theorem finiteAxialTrace_axialL2Projection (J : Finset ℤ) (r : ℤ) (f : CellL2) :
    finiteAxialTrace J (axialL2Projection r f) = if r ∈ J then axialL2Projection r f else 0 := by
  apply finiteTrace_ext
  intro n
  rw [finiteAxialTrace_coeff,axialL2Projection_coeff]
  by_cases hj : r ∈ J <;> by_cases hn : n 0 = r <;> simp [axialL2Projection_coeff,hj,hn] <;>
    exact (finiteTrace_zero_coeff n).symm

/-- The shell operator at axial row `r`, pulled back from padded axial label zero. -/
def paddedAxialShellRow (Q : CellL2 →L[ℂ] CellL2) (r : ℤ) : CellL2 →L[ℂ] CellL2 :=
  (axialTraceToZero r).adjoint.comp (Q.comp (axialTraceToZero r))

/-- The orthogonal row-by-row assembly of the padded shell operators. -/
def finitePaddedShellProjection (J : Finset ℤ) (Q : ℤ → CellL2 →L[ℂ] CellL2) : CellL2 →L[ℂ] CellL2 :=
  ∑ r ∈ J, paddedAxialShellRow (Q r) r

private theorem axialL2Projection_paddedAxialShellRow (Q : CellL2 →L[ℂ] CellL2) (r m : ℤ) (f : CellL2) :
    axialL2Projection r (paddedAxialShellRow Q m f) = if r = m then paddedAxialShellRow Q m f else 0 := by
  by_cases h : r = m
  · subst r
    simp only [paddedAxialShellRow,ContinuousLinearMap.comp_apply,axialTraceToZero_adjoint,
      axialL2Projection_idempotent,ite_true]
  · simp only [paddedAxialShellRow,ContinuousLinearMap.comp_apply,axialTraceToZero_adjoint,
      axialL2Projection_orthogonal h,ite_eq_right h]

theorem axialL2Projection_finitePaddedShellProjection (J : Finset ℤ) (Q : ℤ → CellL2 →L[ℂ] CellL2)
    (r : ℤ) (f : CellL2) :
    axialL2Projection r (finitePaddedShellProjection J Q f) =
      if r ∈ J then paddedAxialShellRow (Q r) r f else 0 := by
  rw [finitePaddedShellProjection,sum_apply,map_sum]
  simp [axialL2Projection_paddedAxialShellRow]

theorem finitePaddedShellProjection_axialL2Projection (J : Finset ℤ) (Q : ℤ → CellL2 →L[ℂ] CellL2)
    (r : ℤ) (f : CellL2) :
    finitePaddedShellProjection J Q (axialL2Projection r f) =
      if r ∈ J then paddedAxialShellRow (Q r) r f else 0 := by
  rw [finitePaddedShellProjection,sum_apply]
  have h (m : ℤ) : paddedAxialShellRow (Q m) m (axialL2Projection r f) =
      if m = r then paddedAxialShellRow (Q m) m f else 0 := by
    by_cases hm : m = r
    · subst m
      simp only [paddedAxialShellRow,ContinuousLinearMap.comp_apply,axialTraceToZero_of_same_row,ite_true]
    · simp only [paddedAxialShellRow,ContinuousLinearMap.comp_apply,axialTraceToZero_of_other_row hm,
        map_zero,ite_eq_right hm]
  simp only [h,Finset.sum_ite_eq']

theorem axialL2Projection_finitePaddedShellProjection_commute (J : Finset ℤ)
    (Q : ℤ → CellL2 →L[ℂ] CellL2) (r : ℤ) (f : CellL2) :
    axialL2Projection r (finitePaddedShellProjection J Q f) =
      finitePaddedShellProjection J Q (axialL2Projection r f) := by
  rw [axialL2Projection_finitePaddedShellProjection,finitePaddedShellProjection_axialL2Projection]

theorem finiteAxialTrace_comp_finitePaddedShellProjection (J : Finset ℤ)
    (Q : ℤ → CellL2 →L[ℂ] CellL2) :
    (finiteAxialTrace J).comp (finitePaddedShellProjection J Q) = finitePaddedShellProjection J Q := by
  apply ContinuousLinearMap.ext
  intro f
  simp only [ContinuousLinearMap.comp_apply,finiteAxialTrace,sum_apply,axialL2Projection_finitePaddedShellProjection]
  rw [finitePaddedShellProjection,sum_apply]
  exact Finset.sum_congr rfl (fun r hr => ite_eq_left hr)

theorem finitePaddedShellProjection_comp_finiteAxialTrace (J : Finset ℤ)
    (Q : ℤ → CellL2 →L[ℂ] CellL2) :
    (finitePaddedShellProjection J Q).comp (finiteAxialTrace J) = finitePaddedShellProjection J Q := by
  apply ContinuousLinearMap.ext
  intro f
  rw [ContinuousLinearMap.comp_apply,finiteAxialTrace,sum_apply,map_sum]
  calc
    _ = ∑ r ∈ J, paddedAxialShellRow (Q r) r f := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [finitePaddedShellProjection_axialL2Projection,ite_eq_left hr]
    _ = _ := by rw [finitePaddedShellProjection,sum_apply]

theorem finitePaddedShellProjection_complement_row (J : Finset ℤ)
    (Q : ℤ → CellL2 →L[ℂ] CellL2) {r : ℤ} (hr : r ∈ J) (f : CellL2) :
    (1-finitePaddedShellProjection J Q) (axialL2Projection r f) =
      (axialTraceToZero r).adjoint ((1-Q r) (axialTraceToZero r f)) := by
  rw [sub_apply,one_apply_eq_self,finitePaddedShellProjection_axialL2Projection,ite_eq_left hr,
    sub_apply,one_apply_eq_self,map_sub,axialTraceToZero_adjoint_apply_apply]
  rfl

theorem axialTraceToZero_finitePaddedShellProjection (J : Finset ℤ)
    (Q : ℤ → CellL2 →L[ℂ] CellL2) {r : ℤ} (hr : r ∈ J)
    (hQ : ∀ f, axialL2Projection 0 (Q r f) = Q r f) (f : CellL2) :
    axialTraceToZero r (finitePaddedShellProjection J Q f) = Q r (axialTraceToZero r f) := by
  rw [← axialTraceToZero_of_same_row r (finitePaddedShellProjection J Q f),
    axialL2Projection_finitePaddedShellProjection,ite_eq_left hr]
  simp only [paddedAxialShellRow,ContinuousLinearMap.comp_apply,axialTraceToZero_apply_adjoint_apply,hQ]

theorem finitePaddedShellProjection_adjoint (J : Finset ℤ) (Q : ℤ → CellL2 →L[ℂ] CellL2)
    (hQ : ∀ r ∈ J, (Q r).adjoint = Q r) :
    (finitePaddedShellProjection J Q).adjoint = finitePaddedShellProjection J Q := by
  rw [finitePaddedShellProjection,map_sum]
  apply Finset.sum_congr rfl
  intro r hr
  simp only [paddedAxialShellRow,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,
    hQ r hr,ContinuousLinearMap.comp_assoc]

set_option maxHeartbeats 800000 in
theorem finitePaddedShellProjection_norm_le (J : Finset ℤ) (Q : ℤ → CellL2 →L[ℂ] CellL2)
    (hQ : ∀ r ∈ J, ‖Q r‖ ≤ 1) : ‖finitePaddedShellProjection J Q‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hχ := axialL2Projection_norm_hasSum (finitePaddedShellProjection J Q f)
  have hf := axialL2Projection_norm_hasSum f
  rw [← hχ.tsum_eq,← hf.tsum_eq]
  refine Summable.tsum_le_tsum ?_ hχ.summable hf.summable
  intro r
  rw [axialL2Projection_finitePaddedShellProjection]
  by_cases hr : r ∈ J
  · rw [ite_eq_left hr]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    change ‖(axialTraceToZero r).adjoint (Q r (axialTraceToZero r f))‖ ≤ ‖axialL2Projection r f‖
    calc
      _ ≤ ‖Q r (axialTraceToZero r f)‖ := axialTraceToZero_adjoint_norm_le _ _
      _ ≤ ‖Q r‖*‖axialTraceToZero r f‖ := (Q r).le_opNorm _
      _ ≤ 1*‖axialTraceToZero r f‖ := mul_le_mul_of_nonneg_right (hQ r hr) (norm_nonneg _)
      _ = ‖axialL2Projection r f‖ := by rw [one_mul,axialTraceToZero_norm]
  · rw [ite_eq_right hr]
    simp

/-- A diagonal Fourier shell mask supported on the trace rows is fixed by
the trace and commutes with each individual axial projection. -/
theorem finiteAxialTrace_mask_structure (J : Finset ℤ) (χ : CellL2 →L[ℂ] CellL2)
    (keep : Index → Prop) [DecidablePred keep]
    (hχ : ∀ f n, mFourierCoeff (χ f) n = if keep n then mFourierCoeff f n else 0)
    (hkeep : ∀ n, keep n → n 0 ∈ J) :
    (finiteAxialTrace J).comp χ = χ ∧
      ∀ r f, axialL2Projection r (χ f) = χ (axialL2Projection r f) := by
  constructor
  · apply ContinuousLinearMap.ext
    intro f
    apply finiteTrace_ext
    intro n
    rw [ContinuousLinearMap.comp_apply,finiteAxialTrace_coeff,hχ]
    by_cases hn : keep n
    · simp [hn,hkeep n hn]
    · simp [hn]
  · intro r f
    apply finiteTrace_ext
    intro n
    rw [axialL2Projection_coeff,hχ,hχ,axialL2Projection_coeff]
    by_cases h : keep n <;> by_cases hr : n 0 = r <;> simp [h,hr]

end PeriodicAcoustic.Class38
