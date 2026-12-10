import PeriodicAcoustic.Class63ActualAxialTailInverse
import PeriodicAcoustic.Class63CenteredCoreMaterialRows

/-! A nonzero physical kernel has a nonzero four-row Fourier core and
solves the exact strong centered row equation with the actual disk forcing. -/

noncomputable section

open UnitAddTorus

namespace PeriodicAcoustic.Class63

open Class38 Class43 Class56 Class59

attribute [local instance] circleHaarMeasureSpace

abbrev literalKernelForce (e : ℝ) (β : Fin 2 → ℝ) (u : formGraph 0) : CellL2 :=
  tailDiskDefect (axialTailEquiv e β) graphTailTrace tailBoundarySign
    (normalizedRightBoundary (coreGraphProjection u))

theorem physicalKernel_centered_boundary_equation (e : ℝ) (β : Fin 2 → ℝ) (u : formGraph 0)
    (hu : Class56.normalizedPencil e β u = 0) :
    let p := coreGraphProjection u
    literalCenteredCoreReference e β p = normalizedLeftBoundary
      (tailDiskDefect (axialTailEquiv e β) graphTailTrace tailBoundarySign (normalizedRightBoundary p)) := by
  have h := physicalKernel_centeredSchur e β u hu (axialTailEquiv e β)
    (axialTailEquiv_toContinuousLinearMap e β) graphTailTrace normalizedRightBoundary
    normalizedLeftBoundary tailBoundarySign leftBoundary_exact_factor rightBoundary_exact_factor
  change literalCenteredCoreReference e β (coreGraphProjection u)-
    normalizedLeftBoundary (tailDiskDefect (axialTailEquiv e β) graphTailTrace tailBoundarySign
      (normalizedRightBoundary (coreGraphProjection u))) = 0 at h
  exact sub_eq_zero.mp h

private theorem finiteAxialTrace_value_core (u : formGraph 0) :
    finiteAxialTrace coreAxialRows (formGraphValue 0 (coreGraphProjection u)) =
      formGraphValue 0 (coreGraphProjection u) := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simp only [mFourierBasis_repr,finiteAxialTrace_coeff,coreGraphProjection_coeff]
  split_ifs <;> rfl

theorem physicalKernel_coreFourier_ne_zero (e : ℝ) (β : Fin 2 → ℝ) (u : formGraph 0)
    (hu : Class56.normalizedPencil e β u = 0) (hne : u ≠ 0) :
    coreFourierRows (formGraphValue 0 (coreGraphProjection u)) ≠ 0 := by
  intro hz
  have hNorm := coreFourierRows_norm_eq_trace (formGraphValue 0 (coreGraphProjection u))
  rw [hz,norm_zero,finiteAxialTrace_value_core] at hNorm
  have hv := norm_eq_zero.mp hNorm.symm
  have hp : coreGraphProjection u = 0 := by
    apply finiteReferenceGraph_eq_of_coeff
    intro n
    rw [hv,map_zero]
  exact hne (physicalKernel_detected_by_core e β u hu (axialTailEquiv e β)
    (axialTailEquiv_toContinuousLinearMap e β) hp)

private theorem literalCentered_boundary_row_equation (e : ℝ) (β : Fin 2 → ℝ)
    (u : formGraph 0) (f : CellL2) (h : literalCenteredCoreReference e β u = normalizedLeftBoundary f)
    (i : Fin 4) (m : TransverseMode) :
    ((Class37.freeTransverseEnergy 1 1 β m-e:ℝ):ℂ)*coreFourierRows (formGraphValue 0 u) i m+
      coreFourierRows (coreAxialBank (formGraphValue 0 u)+centeredValueCorrection u) i m =
      coreFourierRows (leftBoundaryBank (tailTraceInvSqrt f)) i m :=
  literalCentered_full_core_row_equation e β u (leftBoundaryBank (tailTraceInvSqrt f))
    (literalCentered_solution_boundary_is_core e β u f h) h i m

theorem physicalKernel_literal_centered_strong_rows (e : ℝ) (β : Fin 2 → ℝ) (u : formGraph 0)
    (hu : Class56.normalizedPencil e β u = 0) (i : Fin 4) (m : TransverseMode) :
    ((Class37.freeTransverseEnergy 1 1 β m-e:ℝ):ℂ)*coreFourierRows (formGraphValue 0 (coreGraphProjection u)) i m+
      coreFourierRows (coreAxialBank (formGraphValue 0 (coreGraphProjection u))+
        centeredValueCorrection (coreGraphProjection u)) i m =
      coreFourierRows (leftBoundaryBank (tailTraceInvSqrt (literalKernelForce e β u))) i m := by
  unfold literalKernelForce
  have h := physicalKernel_centered_boundary_equation e β u hu
  change literalCenteredCoreReference e β (coreGraphProjection u) =
    normalizedLeftBoundary (tailDiskDefect (axialTailEquiv e β) graphTailTrace tailBoundarySign
      (normalizedRightBoundary (coreGraphProjection u))) at h
  generalize coreGraphProjection u = p at h ⊢
  generalize tailDiskDefect (axialTailEquiv e β) graphTailTrace tailBoundarySign
    (normalizedRightBoundary p) = f at h ⊢
  exact literalCentered_boundary_row_equation e β p f h i m

end PeriodicAcoustic.Class63
