import PeriodicAcoustic.Class63PhysicalCoreFourier
import PeriodicAcoustic.Class63LiteralDiskReduction
import PeriodicAcoustic.Class56NormalizedRowEquation

/-! Bounded physical forcing of the exact centered core gives the
strong transverse Fourier row equation on its four retained rows. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class63

open Class37 Class38 Class43 Class56 Class59

attribute [local instance] circleHaarMeasureSpace

def centeredValueCorrection (u : formGraph 0) : CellL2 :=
  (Complex.I/2 : ℂ) • leftBoundaryBank
    (tailTraceInvSqrt (tailBoundarySign (normalizedRightBoundary u)))

theorem literalCentered_eq_normalized_plus_correction_of_core (e : ℝ) (β : Fin 2 → ℝ)
    (u : formGraph 0) (hu : coreGraphProjection u = u) :
    literalCenteredCoreReference e β u = Class56.normalizedPencil e β u +
      (formGraphValue 0).adjoint (centeredValueCorrection u-rightBoundaryBank (formGraphValue 0 u)) := by
  have hQu : exteriorGraphProjection u = 0 := by
    simp only [exteriorGraphProjection,sub_apply,one_apply_eq_self,hu,sub_self]
  have hLeft : leftBoundaryOnGraph u = 0 := by
    rw [← hu]
    exact leftBoundary_coreProjection u
  have hT := congrArg (fun A : GraphMap => A u) (normalizedPencil_eq_graph_blocks_add_boundary e β)
  simp only [add_apply,exteriorGraphBlock,ContinuousLinearMap.comp_apply,hQu,map_zero,hLeft,add_zero] at hT
  change Class56.normalizedPencil e β u = coreGraphBlock (Class56.normalizedPencil e β) u +
    (formGraphValue 0).adjoint (rightBoundaryBank (formGraphValue 0 u)) at hT
  simp only [literalCenteredCoreReference,centeredCoreReference,add_apply,smul_apply,
    ContinuousLinearMap.comp_apply,hQu,add_zero,normalizedLeftBoundary,centeredValueCorrection,map_smul,map_sub,hT]
  abel

set_option maxHeartbeats 800000 in
/-- On the weak core, the centered operator's value forcing reduces to
the original physical normalized equation plus two bounded corrections. -/
theorem literalCentered_to_normalized_value_forcing (e : ℝ) (β : Fin 2 → ℝ)
    (u : formGraph 0) (f : CellL2) (hu : coreGraphProjection u = u)
    (h : literalCenteredCoreReference e β u = (formGraphValue 0).adjoint f) :
    Class56.normalizedPencil e β u = (formGraphValue 0).adjoint
      (f-centeredValueCorrection u+rightBoundaryBank (formGraphValue 0 u)) := by
  rw [map_add,map_sub,← h,literalCentered_eq_normalized_plus_correction_of_core e β u hu,map_sub]
  abel

def centeredRowForcing (u : formGraph 0) (f : CellL2) : CellL2 :=
  f-centeredValueCorrection u+rightBoundaryBank (formGraphValue 0 u)-
    ((physicalScale:ℂ)⁻¹) • finiteDegreeAxialRowCoupling 3 2 sourceAxialHeight
      Class49.alpha Class49.rawSign_alpha_continuous (formGraphValue 0 u)

theorem literalCentered_weak_row_equation (e : ℝ) (β : Fin 2 → ℝ)
    (u : formGraph 0) (f : CellL2) (hu : coreGraphProjection u = u)
    (h : literalCenteredCoreReference e β u = (formGraphValue 0).adjoint f)
    (i : Fin 4) (m : TransverseMode) :
    ((freeTransverseEnergy 1 1 β m-e:ℝ):ℂ) * coreFourierRows (formGraphValue 0 u) i m =
      coreFourierRows (centeredRowForcing u f) i m := by
  have hT := literalCentered_to_normalized_value_forcing e β u f hu h
  rw [← sourceStationaryNormalizedPencil_plus] at hT
  let n : Index := Fin.cons (coreAxialLabel i) m
  have hrows : n 0 ∈ crossingReferenceRows := by
    change coreAxialLabel i ∈ crossingReferenceRows
    have hi := mem_coreAxialRows (coreAxialLabel i)
    have hi' := hi.mp ((coreAxialLabel_mem_rows _).mpr ⟨i,rfl⟩)
    rw [crossingReferenceRows,Finset.mem_Icc]
    omega
  have hRow := sourceStationaryNormalizedRow_equation sourceAxialHeight e β u _ hT n hrows
  have hTail : (fun j : Fin 2 => n j.succ) = m := by funext j; rfl
  simpa only [physicalFourierRowsCLM_apply,centeredRowForcing,hTail] using hRow

/-- Every weak centered-core solution with bounded value forcing lies in
the strong transverse kinetic domain on all four literal rows. -/
theorem literalCentered_weak_has_strong_rows (e : ℝ) (β : Fin 2 → ℝ)
    (u : formGraph 0) (f : CellL2) (hu : coreGraphProjection u = u)
    (h : literalCenteredCoreReference e β u = (formGraphValue 0).adjoint f) (i : Fin 4) :
    Summable fun m : TransverseMode =>
      ‖(freeTransverseEnergy 1 1 β m:ℂ)*coreFourierRows (formGraphValue 0 u) i m‖^2 := by
  let v := coreFourierRows (formGraphValue 0 u) i
  let g := coreFourierRows (centeredRowForcing u f) i
  have hS := transverseBlock_summable_sq ((e:ℂ) • v+g)
  apply hS.congr
  intro m
  simp only [lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  have he : (e:ℂ)*v m+g m = (freeTransverseEnergy 1 1 β m:ℂ)*v m := by
    have hm := literalCentered_weak_row_equation e β u f hu h i m
    change ((freeTransverseEnergy 1 1 β m-e:ℝ):ℂ)*v m = g m at hm
    rw [← hm,Complex.ofReal_sub]
    ring
  rw [he]

end PeriodicAcoustic.Class63
