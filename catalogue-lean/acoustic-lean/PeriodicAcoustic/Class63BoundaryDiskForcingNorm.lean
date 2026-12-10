import PeriodicAcoustic.Class63BoundaryFourierWeights
import PeriodicAcoustic.Class63ActualAxialTailInverse

/-! The actual normalized tail disk gives the required boundary
forcing norm in the transverse Fourier chart. -/

noncomputable section

open UnitAddTorus

namespace PeriodicAcoustic.Class63

open Class38 Class56

attribute [local instance] circleHaarMeasureSpace

theorem finiteAxialTrace_weightedAxialTrace (F : Finset ℤ) (w : ℤ → ℝ) (f : CellL2) :
    finiteAxialTrace F (weightedAxialTrace F w f) = weightedAxialTrace F w f := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simp only [mFourierBasis_repr,finiteAxialTrace_coeff,weightedAxialTrace_coeff]
  split_ifs <;> rfl

theorem normalizedRightBoundary_supported (u : formGraph 0) :
    finiteAxialTrace tailBoundaryAxialRows (normalizedRightBoundary u) = normalizedRightBoundary u := by
  exact finiteAxialTrace_weightedAxialTrace _ _ _

theorem literalTailDisk_forcing_fourier_norm (e : ℝ) (β : Fin 2 → ℝ) (u : formGraph 0) :
    let D := tailDiskDefect (axialTailEquiv e β) graphTailTrace tailBoundarySign
    let f := normalizedRightBoundary u
    ‖boundaryFourierRows (D f)‖ ≤ (1/2:ℝ)*‖boundaryFourierRows f‖ := by
  let D := tailDiskDefect (axialTailEquiv e β) graphTailTrace tailBoundarySign
  let f := normalizedRightBoundary u
  change ‖boundaryFourierRows (D f)‖ ≤ (1/2:ℝ)*‖boundaryFourierRows f‖
  rw [boundaryFourierRows_norm_eq_trace,boundaryFourierRows_norm_eq_trace,
    show finiteAxialTrace tailBoundaryAxialRows f = f from normalizedRightBoundary_supported u]
  calc
    _ ≤ ‖D f‖ := ((finiteAxialTrace tailBoundaryAxialRows).le_of_opNorm_le
      (finiteAxialTrace_norm_le _) (D f)).trans_eq (one_mul _)
    _ ≤ ‖D‖*‖f‖ := D.le_opNorm f
    _ ≤ _ := mul_le_mul_of_nonneg_right (literalAxialTailDisk e β) (norm_nonneg f)

end PeriodicAcoustic.Class63
