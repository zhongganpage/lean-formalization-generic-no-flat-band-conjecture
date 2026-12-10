import PeriodicAcoustic.Class63LiteralStencilOperators
import PeriodicAcoustic.Class63CenteredStencilAction
import PeriodicAcoustic.Class63PhysicalKernelStrongRows
import PeriodicAcoustic.Class63BoundaryDiskForcingNorm

/-! The source strong centered core and both weighted boundary actions
in the actual physical kernel, with the disk forcing bound. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class63

open Class56 Class59

attribute [local instance] circleHaarMeasureSpace

theorem coreFourierRows_centeredLeft (f : CellL2) (i : Fin 4) (m : TransverseMode) :
    coreFourierRows (leftBoundaryBank (tailTraceInvSqrt f)) i m =
      literalLeftStencilAction (boundaryFourierRows f) i m := by
  rw [coreFourierRows_leftBank,literalLeftStencilAction]
  apply Finset.sum_congr rfl
  intro j _
  have h : (boundaryFourierRows (tailTraceInvSqrt f) j : TransverseMode → ℂ) =
      fun k => ((Real.sqrt (tailWeight j : ℝ))⁻¹ : ℂ)*boundaryFourierRows f j k := by
    funext k
    exact boundaryFourierRows_invSqrt f j k
  rw [h]

theorem boundaryFourierRows_centeredRight (u : formGraph 0) (i : Fin 4) (m : TransverseMode) :
    boundaryFourierRows (normalizedRightBoundary u) i m =
      literalRightStencilAction (coreFourierRows (formGraphValue 0 u)) i m := by
  simp only [normalizedRightBoundary,ContinuousLinearMap.comp_apply,boundaryFourierRows_invSqrt,
    boundaryFourierRows_rightBank,literalRightStencilAction]

private theorem physicalKernel_strong_domain (e : ℝ) (β : Fin 2 → ℝ) (u : formGraph 0)
    (hu : Class56.normalizedPencil e β u = 0) (i : Fin 4) :
    Summable fun m : TransverseMode => ‖(Class37.freeTransverseEnergy 1 1 β m:ℂ)*
      coreFourierRows (formGraphValue 0 (coreGraphProjection u)) i m‖^2 := by
  have h := physicalKernel_centered_boundary_equation e β u hu
  change literalCenteredCoreReference e β (coreGraphProjection u) =
    normalizedLeftBoundary (tailDiskDefect (axialTailEquiv e β) graphTailTrace tailBoundarySign
      (normalizedRightBoundary (coreGraphProjection u))) at h
  generalize coreGraphProjection u = p at h ⊢
  generalize tailDiskDefect (axialTailEquiv e β) graphTailTrace tailBoundarySign
    (normalizedRightBoundary p) = f at h
  exact literalCentered_boundary_force_has_strong_rows e β p f h i

/-- Each nonzero physical kernel supplies a nonzero vector in the
strong centered domain and the correct bounded return forcing. -/
theorem physicalKernel_literal_strong_stencil (e : ℝ) (β : Fin 2 → ℝ) (u : formGraph 0)
    (hu : Class56.normalizedPencil e β u = 0) (hne : u ≠ 0) :
    ∃ (x f y : CoreTransverseRows), x ≠ 0 ∧ ‖f‖ ≤ (1/2:ℝ)*‖y‖ ∧
      (∀ i, Summable fun m : TransverseMode => ‖(Class37.freeTransverseEnergy 1 1 β m:ℂ)*x i m‖^2) ∧
      (∀ i m, ((Class37.freeTransverseEnergy 1 1 β m-e:ℝ):ℂ)*x i m+literalCenteredStencilAction x i m =
        literalLeftStencilAction f i m) ∧
      ∀ i m, y i m = literalRightStencilAction x i m := by
  let p := coreGraphProjection u
  let force := literalKernelForce e β u
  refine ⟨coreFourierRows (formGraphValue 0 p),boundaryFourierRows force,
    boundaryFourierRows (normalizedRightBoundary p),physicalKernel_coreFourier_ne_zero e β u hu hne,
    literalTailDisk_forcing_fourier_norm e β p,physicalKernel_strong_domain e β u hu,?_,
    boundaryFourierRows_centeredRight p⟩
  intro i m
  have h := physicalKernel_literal_centered_strong_rows e β u hu i m
  rw [coreFourierRows_centeredMaterial,coreFourierRows_centeredLeft] at h
  exact h

end PeriodicAcoustic.Class63
