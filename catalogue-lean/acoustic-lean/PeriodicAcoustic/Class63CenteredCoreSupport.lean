import PeriodicAcoustic.Class63CenteredWeakRows
import PeriodicAcoustic.Class63AxialTailCompression

/-! The literal boundary-forced centered inverse remains on the core
and therefore has the strong transverse row regularity of that core. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class63

open Class38 Class56 Class59 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem exteriorValue_eq_trace_complement (u : formGraph 0) :
    formGraphValue 0 (exteriorGraphProjection u) =
      formGraphValue 0 u-finiteAxialTrace coreAxialRows (formGraphValue 0 u) := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simp only [map_sub,lp.coeFn_sub,Pi.sub_apply,mFourierBasis_repr,exteriorGraphProjection_coeff,finiteAxialTrace_coeff]
  by_cases hn : n 0 ∈ coreAxialRows <;> simp [hn]

private theorem coreTrace_leftBank (f : CellL2) :
    finiteAxialTrace coreAxialRows (leftBoundaryBank f) = leftBoundaryBank f := by
  simp only [axialBoundaryBank,sum_apply,map_sum]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro m _
  simp only [normalizedReferenceHop,finiteAxialHop,smul_apply,ContinuousLinearMap.comp_apply,map_smul,
    finiteAxialTrace_axialL2Projection,ite_eq_left hr]

theorem exteriorProjection_normalizedLeftBoundary (f : CellL2) :
    exteriorGraphProjection (normalizedLeftBoundary f) = 0 := by
  apply ext_inner_left ℂ
  intro v
  rw [inner_zero_right]
  have h := ContinuousLinearMap.adjoint_inner_right exteriorGraphProjection v (normalizedLeftBoundary f)
  rw [exteriorProjection_adjoint] at h
  rw [h]
  have hV := ContinuousLinearMap.adjoint_inner_right (formGraphValue 0) (exteriorGraphProjection v)
    (leftBoundaryBank (tailTraceInvSqrt f))
  change inner ℂ (exteriorGraphProjection v)
    ((formGraphValue 0).adjoint (leftBoundaryBank (tailTraceInvSqrt f))) = 0
  rw [hV,exteriorValue_eq_trace_complement,inner_sub_left]
  have ht := ContinuousLinearMap.adjoint_inner_right (finiteAxialTrace coreAxialRows) (formGraphValue 0 v)
    (leftBoundaryBank (tailTraceInvSqrt f))
  rw [finiteAxialTrace_adjoint,coreTrace_leftBank] at ht
  rw [ht,sub_self]

private theorem exteriorProjection_idem (u : formGraph 0) :
    exteriorGraphProjection (exteriorGraphProjection u) = exteriorGraphProjection u := by
  apply finiteReferenceGraph_eq_of_coeff
  intro n
  simp only [exteriorGraphProjection_coeff]
  split_ifs <;> rfl

theorem literalCenteredCore_exterior_apply (e : ℝ) (β : Fin 2 → ℝ) (u : formGraph 0) :
    exteriorGraphProjection (literalCenteredCoreReference e β u) = exteriorGraphProjection u := by
  simp only [literalCenteredCoreReference,centeredCoreReference,add_apply,smul_apply,
    ContinuousLinearMap.comp_apply,map_add,map_smul,coreGraphBlock,exterior_core_apply,
    exteriorProjection_idem,exteriorProjection_normalizedLeftBoundary,smul_zero,zero_add,add_zero]

theorem literalCentered_solution_boundary_is_core (e : ℝ) (β : Fin 2 → ℝ) (u : formGraph 0) (f : CellL2)
    (h : literalCenteredCoreReference e β u = normalizedLeftBoundary f) : coreGraphProjection u = u := by
  have hQ := congrArg exteriorGraphProjection h
  rw [literalCenteredCore_exterior_apply,exteriorProjection_normalizedLeftBoundary] at hQ
  change u-coreGraphProjection u = 0 at hQ
  exact (sub_eq_zero.mp hQ).symm

theorem literalCentered_boundary_force_has_strong_rows (e : ℝ) (β : Fin 2 → ℝ)
    (u : formGraph 0) (f : CellL2) (h : literalCenteredCoreReference e β u = normalizedLeftBoundary f)
    (i : Fin 4) : Summable fun m : TransverseMode =>
      ‖(Class37.freeTransverseEnergy 1 1 β m:ℂ)*coreFourierRows (formGraphValue 0 u) i m‖^2 :=
  literalCentered_weak_has_strong_rows e β u (leftBoundaryBank (tailTraceInvSqrt f))
    (literalCentered_solution_boundary_is_core e β u f h) h i

end PeriodicAcoustic.Class63
