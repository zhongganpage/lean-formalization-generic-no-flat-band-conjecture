import PeriodicAcoustic.Class41LayeredShellMatrix
import PeriodicAcoustic.Class44RowFourierBlock

/-! Assemble the actual retained axial matrix from its transverse rows. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class44

open Class35 Class38 Class39 Class41 Class43

/-- Express the transverse envelope on the two named circle coordinates. -/
def layeredRowOnTwoCircles (e : C(TransverseCell, ℂ)) : C(UnitAddCircle × UnitAddCircle, ℂ) :=
  ⟨fun x => e ![x.1,x.2], e.continuous.comp (continuous_pi fun i => by
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd)⟩

theorem layeredOmittedEntryMultiplier_eq_rowSymbol
    (N : ℕ) (s : ℂ) (d U : Cell → ℝ) (hd : Continuous d) (hU : Continuous U) (r m : ℤ) :
    layeredOmittedEntryMultiplier N s d U hd hU r m =
      continuousScalarL2Mul (rowTransverseSymbol
        (layeredRowOnTwoCircles (omittedShellMatrixEnvelope N s d U hd hU r m))) := by
  unfold layeredOmittedEntryMultiplier
  congr 1
  ext x
  have hx : transversePoint x = ![x 1,x 2] := by
    funext i
    fin_cases i <;> rfl
  change omittedShellMatrixEnvelope N s d U hd hU r m (transversePoint x) =
    omittedShellMatrixEnvelope N s d U hd hU r m ![x 1,x 2]
  rw [hx]

/-- One common phase bound for all retained rows bounds the physical
omitted matrix. The factor counts the ordered pairs of axial labels. -/
theorem finiteOmittedAxialMatrix_layeredShell_norm_le_of_rowBounds
    (N : ℕ) (rows : Finset ℤ) (s : ℂ)
    (d U : Cell → ℝ) (hd : Continuous d) (hU : Continuous U)
    (Q : ℤ → CellL2 →L[ℂ] CellL2) (hQ : ∀ r ∈ rows, (Q r).adjoint = Q r)
    (hzero : ∀ r ∈ rows, ∀ f, axialL2Projection 0 (Q r f) = Q r f)
    (ε : ℝ) (hRows : ∀ r ∈ rows, ∀ m ∈ rows,
      let e := layeredRowOnTwoCircles (omittedShellMatrixEnvelope N s d U hd hU r m)
      ‖(Q r).comp ((continuousScalarL2Mul (rowTransverseSymbol e)).comp (Q m))‖ ≤ ε) :
    let χ := finitePaddedShellProjection rows Q
    let K := finiteOmittedAxialMatrix N rows
      (class39OmittedBlocks s (axialProfileMultiplier d hd) (axialProfileMultiplier U hU))
    ‖χ.comp (K.comp χ)‖ ≤ (rows.card:ℝ)^2*ε := by
  have h := finiteOmittedAxialMatrix_layeredShell_norm_le N rows s d U hd hU Q hQ hzero
  refine h.trans ?_
  calc
    _ ≤ ∑ r ∈ rows, ∑ m ∈ rows, ε := by
      apply Finset.sum_le_sum
      intro r hr
      apply Finset.sum_le_sum
      intro m hm
      rw [layeredOmittedEntryMultiplier_eq_rowSymbol]
      exact hRows r hr m hm
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

end PeriodicAcoustic.Class44
