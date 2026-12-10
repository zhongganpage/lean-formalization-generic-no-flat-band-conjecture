import PeriodicAcoustic.Class39ShellMatrixParseval
import PeriodicAcoustic.Class38PaddedTraceTails

/-! Retained axial entries of the physical pencil are transported to
ordinary transverse multiplier operators, even when the shell is not
diagonal in the transverse Fourier basis. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators Classical ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class41

open Class31 Class35 Class37 Class38 Class39 Class43

attribute [local instance] circleHaarMeasureSpace

private def liftTransverseEnvelope (f : C(TransverseCell, ℂ)) : C(Cell, ℂ) :=
  ⟨f ∘ transversePoint, f.continuous.comp (continuous_pi fun i => continuous_apply i.succ)⟩

/-- The bounded multiplier by the physical transverse envelope of a
retained pair of axial indices. -/
def layeredOmittedEntryMultiplier (N : ℕ) (s : ℂ) (d U : Cell → ℝ)
    (hd : Continuous d) (hU : Continuous U) (r m : ℤ) : CellL2 →L[ℂ] CellL2 :=
  continuousScalarL2Mul (liftTransverseEnvelope (omittedShellMatrixEnvelope N s d U hd hU r m))

private theorem transverseLift_inner_mul (f : C(TransverseCell, ℂ)) (v u : TransverseL2) :
    inner ℂ (transverseL2Lift v) (continuousScalarL2Mul (liftTransverseEnvelope f) (transverseL2Lift u)) =
      ∫ y : TransverseCell, f y*(conj (v y)*u y) := by
  let g (y : TransverseCell) : ℂ := f y*(conj (v y)*u y)
  have hg : AEStronglyMeasurable g (volume : Measure TransverseCell) :=
    f.continuous.aestronglyMeasurable.mul
      ((Complex.continuous_conj.comp_aestronglyMeasurable (Lp.memLp v).1).mul (Lp.memLp u).1)
  have hp := transversePoint_measurePreserving
  rw [L2.inner_def]
  calc
    _ = ∫ x : Cell, g (transversePoint x) := by
      apply integral_congr_ae
      filter_upwards [continuousScalarL2Mul_ae (liftTransverseEnvelope f) (transverseL2Lift u),
        transverseL2Lift_ae v,transverseL2Lift_ae u] with x hx hv hu
      rw [RCLike.inner_apply,hx,hv,hu]
      change (f (transversePoint x)*u (transversePoint x))*conj (v (transversePoint x)) =
        f (transversePoint x)*(conj (v (transversePoint x))*u (transversePoint x))
      ring
    _ = _ := by
      simpa only [hp.map_eq] using
        (integral_map hp.aemeasurable (by rw [hp.map_eq]; exact hg)).symm

private theorem axialSliceMul_eq_trace (d : Cell → ℝ) (hd : Continuous d) (r m : ℤ)
    (f g : CellL2) :
    inner ℂ (axialL2Projection r f) (axialProfileMultiplier d hd (axialL2Projection m g)) =
      inner ℂ (axialTraceToZero r f)
        (continuousScalarL2Mul (liftTransverseEnvelope
          ⟨fun y => axialSliceFourierCoeff d y (r-m),axialSliceFourierCoeff_continuous d hd (r-m)⟩)
          (axialTraceToZero m g)) := by
  have hs (k : ℤ) (v : CellL2) : AxialL2SupportedOn {k} (axialL2Projection k v) := by
    simpa only [one_smul] using smul_axialL2Projection_support v k 1
  rw [axialProfileMultiplier_pair_eq_slice d hd (hs r f) (hs m g),
    axialTraceToZero_eq_transverseSectorForcing r,axialTraceToZero_eq_transverseSectorForcing m,
    transverseLift_inner_mul]
  simp only [ContinuousMap.coe_mk,transverseSectorForcing,axialL2Projection_idempotent]

/-- On each omitted pair, the physical block is the lifted transverse
multiplier between the two partial axial isometries. -/
theorem finiteOmittedAxialEntry_eq_layeredMultiplier (N : ℕ) (s : ℂ) (d U : Cell → ℝ)
    (hd : Continuous d) (hU : Continuous U) (r m : ℤ) :
    (if IsOmittedAxialPair N r m then
      projectedAxialBlock (class39OmittedBlocks s (axialProfileMultiplier d hd)
        (axialProfileMultiplier U hU)) r m else 0) =
      (axialTraceToZero r).adjoint.comp
        ((layeredOmittedEntryMultiplier N s d U hd hU r m).comp (axialTraceToZero m)) := by
  classical
  by_cases ho : IsOmittedAxialPair N r m
  · rw [ite_eq_left ho]
    ext f : 1
    apply ext_inner_left ℂ
    intro g
    simp only [projectedAxialBlock,class39OmittedBlocks,ContinuousLinearMap.comp_apply,
      ← axialL2Projection_inner,add_apply,smul_apply,inner_add_right,inner_smul_right,
      ContinuousLinearMap.adjoint_inner_right,axialSliceMul_eq_trace,layeredOmittedEntryMultiplier,
      omittedShellMatrixEnvelope,ite_eq_left ho]
    have hadd (a b : C(TransverseCell, ℂ)) :
        liftTransverseEnvelope (a+b) = liftTransverseEnvelope a+liftTransverseEnvelope b := rfl
    have hsmul (c : ℂ) (a : C(TransverseCell, ℂ)) :
        liftTransverseEnvelope (c • a) = c • liftTransverseEnvelope a := rfl
    rw [hadd,hsmul,map_add,map_smul,add_apply,smul_apply,inner_add_right,inner_smul_right]
    rfl
  · simp only [ho,ite_false,layeredOmittedEntryMultiplier,omittedShellMatrixEnvelope]
    have hz : liftTransverseEnvelope 0 = 0 := rfl
    rw [hz,map_zero,ContinuousLinearMap.zero_comp,ContinuousLinearMap.comp_zero]

private theorem axialTraceToZero_opNorm_le (r : ℤ) : ‖axialTraceToZero r‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul,axialTraceToZero_norm]
  exact axialL2Projection_norm_le _ _

/-- The finite physical shell compression is bounded by the sum of the
norms of the compressed transverse multipliers. -/
theorem finiteOmittedAxialMatrix_layeredShell_norm_le (N : ℕ) (rows : Finset ℤ) (s : ℂ)
    (d U : Cell → ℝ) (hd : Continuous d) (hU : Continuous U)
    (Q : ℤ → CellL2 →L[ℂ] CellL2) (hQ : ∀ r ∈ rows, (Q r).adjoint = Q r)
    (hzero : ∀ r ∈ rows, ∀ f, axialL2Projection 0 (Q r f) = Q r f) :
    let χ := finitePaddedShellProjection rows Q
    let K := finiteOmittedAxialMatrix N rows
      (class39OmittedBlocks s (axialProfileMultiplier d hd) (axialProfileMultiplier U hU))
    ‖χ.comp (K.comp χ)‖ ≤ ∑ r ∈ rows, ∑ m ∈ rows,
      ‖(Q r).comp ((layeredOmittedEntryMultiplier N s d U hd hU r m).comp (Q m))‖ := by
  dsimp only
  let χ := finitePaddedShellProjection rows Q
  let D (r m : ℤ) := (Q r).comp ((layeredOmittedEntryMultiplier N s d U hd hU r m).comp (Q m))
  let W := class39OmittedBlocks s (axialProfileMultiplier d hd) (axialProfileMultiplier U hU)
  have hχ : χ.adjoint = χ := finitePaddedShellProjection_adjoint rows Q hQ
  have hTrace (r : ℤ) (hr : r ∈ rows) : (axialTraceToZero r).comp χ = (Q r).comp (axialTraceToZero r) := by
    ext f : 1
    exact axialTraceToZero_finitePaddedShellProjection rows Q hr (hzero r hr) f
  have hTrace' (r : ℤ) (hr : r ∈ rows) :
      χ.comp (axialTraceToZero r).adjoint = (axialTraceToZero r).adjoint.comp (Q r) := by
    simpa only [ContinuousLinearMap.adjoint_comp,hχ,hQ r hr] using
      congrArg ContinuousLinearMap.adjoint (hTrace r hr)
  have hEntry (r m : ℤ) (hr : r ∈ rows) (hm : m ∈ rows) :
      χ.comp ((if IsOmittedAxialPair N r m then projectedAxialBlock W r m else 0).comp χ) =
        (axialTraceToZero r).adjoint.comp ((D r m).comp (axialTraceToZero m)) := by
    have he := finiteOmittedAxialEntry_eq_layeredMultiplier N s d U hd hU r m
    change (if IsOmittedAxialPair N r m then projectedAxialBlock W r m else 0) = _ at he
    let M := layeredOmittedEntryMultiplier N s d U hd hU r m
    rw [he]
    calc
      _ = (χ.comp (axialTraceToZero r).adjoint).comp (M.comp ((axialTraceToZero m).comp χ)) := by
        simp only [M,ContinuousLinearMap.comp_assoc]
      _ = _ := by rw [hTrace' r hr,hTrace m hm]; simp only [D,M,ContinuousLinearMap.comp_assoc]
  have hSum : χ.comp ((finiteOmittedAxialMatrix N rows W).comp χ) =
      ∑ r ∈ rows, ∑ m ∈ rows, (axialTraceToZero r).adjoint.comp ((D r m).comp (axialTraceToZero m)) := by
    ext f : 1
    simp only [finiteOmittedAxialMatrix,ContinuousLinearMap.comp_apply,sum_apply,map_sum]
    apply Finset.sum_congr rfl
    intro r hr
    apply Finset.sum_congr rfl
    intro m hm
    exact congrArg (fun T : CellL2 →L[ℂ] CellL2 => T f) (hEntry r m hr hm)
  change ‖χ.comp ((finiteOmittedAxialMatrix N rows W).comp χ)‖ ≤ _
  rw [hSum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => (norm_sum_le _ _).trans ?_)
  apply Finset.sum_le_sum
  intro m _
  have ha : ‖(axialTraceToZero r).adjoint‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    rw [one_mul]
    exact axialTraceToZero_adjoint_norm_le r f
  calc
    _ ≤ ‖(axialTraceToZero r).adjoint‖*‖(D r m).comp (axialTraceToZero m)‖ :=
      (axialTraceToZero r).adjoint.opNorm_comp_le _
    _ ≤ 1*(‖D r m‖*1) := mul_le_mul ha
      (((D r m).opNorm_comp_le _).trans
        (mul_le_mul_of_nonneg_left (axialTraceToZero_opNorm_le m) (norm_nonneg _)))
      (norm_nonneg _) zero_le_one
    _ = _ := by rw [one_mul,mul_one]

end PeriodicAcoustic.Class41
