import PeriodicAcoustic.Class63StencilConvolution
import PeriodicAcoustic.Class63PhysicalHopFourier
import PeriodicAcoustic.Class63CenteredCoreMaterialRows
import PeriodicAcoustic.Class63BoundaryFourierWeights

/-! The literal core and boundary banks in their physical transverse
Fourier rows. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class63

open Class56 Class59

attribute [local instance] circleHaarMeasureSpace

theorem axialBoundaryBank_fourier_stencil (F G : Finset ℤ) (r : ℤ) (hr : r ∈ F)
    (m : TransverseMode) (f : CellL2) :
    mFourierCoeff (axialBoundaryBank F G f) (Fin.cons r m) =
      ∑ s ∈ G, transverseStencilAction (normalizedAxialStencil r s) (fun k => mFourierCoeff f (Fin.cons s k)) m := by
  let n : Index := Fin.cons r m
  have h := congrArg (fun g : CellL2 => mFourierCoeff g n) (axialProjection_axialBoundaryBank F G r f)
  change mFourierCoeff (axialL2Projection r (axialBoundaryBank F G f)) n =
    mFourierCoeff ((if r ∈ F then ∑ s ∈ G, normalizedReferenceHop r s f else 0) : CellL2) n at h
  rw [ite_eq_left hr,axialL2Projection_coeff,ite_eq_left (show n 0 = r from rfl)] at h
  simp only [← coefficientCLM_apply n,map_sum] at h
  simp only [coefficientCLM_apply] at h
  rw [show mFourierCoeff (axialBoundaryBank F G f) (Fin.cons r m) = _ from h]
  apply Finset.sum_congr rfl
  intro s _
  exact normalizedReferenceHop_fourier_stencil r s m f

private theorem coreAxialRows_image : Finset.univ.image coreAxialLabel = coreAxialRows := by
  ext r
  simp only [Finset.mem_image,Finset.mem_univ,true_and,coreAxialLabel_mem_rows]

private theorem tailBoundaryAxialRows_image : Finset.univ.image tailAxialLabel = tailBoundaryAxialRows := by
  ext r
  simp only [Finset.mem_image,Finset.mem_univ,true_and,tailAxialLabel_mem_boundary]

theorem coreFourierRows_coreBank (f : CellL2) (i : Fin 4) (m : TransverseMode) :
    coreFourierRows (coreAxialBank f) i m =
      ∑ j : Fin 4, transverseStencilAction (normalizedAxialStencil (coreAxialLabel i) (coreAxialLabel j))
        (coreFourierRows f j) m := by
  rw [physicalFourierRowsCLM_apply,coreAxialBank,
    axialBoundaryBank_fourier_stencil _ _ _ ((coreAxialLabel_mem_rows _).mpr ⟨i,rfl⟩),
    ← coreAxialRows_image,Finset.sum_image (fun _ _ _ _ h => coreAxialLabel_injective h)]
  apply Finset.sum_congr rfl
  intro j _
  congr 1

theorem coreFourierRows_leftBank (f : CellL2) (i : Fin 4) (m : TransverseMode) :
    coreFourierRows (leftBoundaryBank f) i m =
      ∑ j : Fin 4, transverseStencilAction (leftBoundaryStencil i j) (boundaryFourierRows f j) m := by
  rw [physicalFourierRowsCLM_apply,axialBoundaryBank_fourier_stencil _ _ _
    ((coreAxialLabel_mem_rows _).mpr ⟨i,rfl⟩), ← tailBoundaryAxialRows_image,
    Finset.sum_image (fun _ _ _ _ h => tailAxialLabel_injective h)]
  apply Finset.sum_congr rfl
  intro j _
  congr 1

theorem boundaryFourierRows_rightBank (f : CellL2) (i : Fin 4) (m : TransverseMode) :
    boundaryFourierRows (rightBoundaryBank f) i m =
      ∑ j : Fin 4, transverseStencilAction (rightBoundaryStencil i j) (coreFourierRows f j) m := by
  rw [physicalFourierRowsCLM_apply,axialBoundaryBank_fourier_stencil _ _ _
    ((tailAxialLabel_mem_boundary _).mpr ⟨i,rfl⟩), ← coreAxialRows_image,
    Finset.sum_image (fun _ _ _ _ h => coreAxialLabel_injective h)]
  apply Finset.sum_congr rfl
  intro j _
  congr 1

end PeriodicAcoustic.Class63
