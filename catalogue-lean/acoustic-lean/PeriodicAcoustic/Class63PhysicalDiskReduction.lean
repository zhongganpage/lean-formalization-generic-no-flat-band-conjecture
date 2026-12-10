import PeriodicAcoustic.Class63PhysicalSchurKernel
import PeriodicAcoustic.Class63TailDiskGain

/-! Applying the disk centered at the signed boundary identity to the exact physical Schur equation. -/

noncomputable section

open UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class63

attribute [local instance] circleHaarMeasureSpace

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-- The centered four-row block extended by the identity on the axial exterior. -/
def centeredCoreReference (e : ℝ) (β : Fin 2 → ℝ)
    (L : Y →L[ℂ] formGraph 0) (R : formGraph 0 →L[ℂ] Y) (S : Y →L[ℂ] Y) : GraphMap :=
  coreGraphBlock (Class56.normalizedPencil e β)+exteriorGraphProjection+
    (Complex.I/2 : ℂ) • L.comp (S.comp R)

/-- The defect relative to the signed imaginary center of the tail disk. -/
def tailDiskDefect (A : formGraph 0 ≃L[ℂ] formGraph 0) (J : formGraph 0 →L[ℂ] Y)
    (S : Y →L[ℂ] Y) : Y →L[ℂ] Y :=
  J.comp (A.symm.toContinuousLinearMap.comp J.adjoint)+(Complex.I/2 : ℂ) • S

/-- Rewriting the exact physical Schur equation around the signed disk center. -/
theorem physicalKernel_centeredSchur (e : ℝ) (β : Fin 2 → ℝ) (u : formGraph 0)
    (hu : Class56.normalizedPencil e β u = 0)
    (A : formGraph 0 ≃L[ℂ] formGraph 0)
    (hA : A.toContinuousLinearMap = exteriorGraphReference (Class56.normalizedPencil e β))
    (J R : formGraph 0 →L[ℂ] Y) (L : Y →L[ℂ] formGraph 0) (S : Y →L[ℂ] Y)
    (hL : leftBoundaryOnGraph = L.comp J) (hR : rightBoundaryOnGraph = J.adjoint.comp R) :
    (centeredCoreReference e β L R S-L.comp ((tailDiskDefect A J S).comp R))
      (coreGraphProjection u) = 0 := by
  have h := physicalKernel_exactSchur e β u hu A hA
  rw [hL,hR] at h
  simp only [sub_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe] at h
  simp only [centeredCoreReference,tailDiskDefect,sub_apply,
    add_apply,smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,exterior_core_apply,add_zero,map_add,map_smul]
  convert h using 1
  abel

/-- Actual physical injectivity follows from the signed trace bound on the
exact exterior inverse and the strict gain of the centered four-row inverse. -/
theorem normalizedPencil_injective_of_signedTrace_and_gain (e : ℝ) (β : Fin 2 → ℝ)
    (A M : formGraph 0 ≃L[ℂ] formGraph 0)
    (J R : formGraph 0 →L[ℂ] Y) (L : Y →L[ℂ] formGraph 0) (S : Y →L[ℂ] Y)
    (Sx : GraphMap)
    (hA : A.toContinuousLinearMap = exteriorGraphReference (Class56.normalizedPencil e β))
    (hM : M.toContinuousLinearMap = centeredCoreReference e β L R S)
    (hL : leftBoundaryOnGraph = L.comp J) (hR : rightBoundaryOnGraph = J.adjoint.comp R)
    (hSym : IsSelfAdjoint S) (hSign : ∀ f, ‖S f‖ = ‖f‖)
    (hIntertwine : ∀ u, J (Sx u) = S (J u))
    (hTrace : ∀ u, ‖J u‖^2 ≤ (inner ℂ (Sx u) (A u)).im)
    (hGain : ‖R.comp (M.symm.toContinuousLinearMap.comp L)‖ < (2 : ℝ)) :
    Function.Injective (Class56.normalizedPencil e β) := by
  have hDisk : ‖tailDiskDefect A J S‖ ≤ (1/2 : ℝ) :=
    compressedTailInverse_disk A J Sx S hSym hSign hIntertwine hTrace
  have hSchur := schur_injective_of_disk_gain M L R (tailDiskDefect A J S) hDisk hGain
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  apply physicalKernel_detected_by_core e β u hu A hA
  apply (injective_iff_map_eq_zero _).mp hSchur
  rw [hM]
  exact physicalKernel_centeredSchur e β u hu A hA J R L S hL hR

end PeriodicAcoustic.Class63
