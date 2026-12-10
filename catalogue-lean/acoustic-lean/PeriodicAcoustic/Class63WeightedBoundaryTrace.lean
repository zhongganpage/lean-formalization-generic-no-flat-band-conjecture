import PeriodicAcoustic.Class63PhysicalDiskReduction
import PeriodicAcoustic.Class56ReferenceSign
import PeriodicAcoustic.Class38FiniteTraceProjection

/-! The source's diagonal boundary trace and normalized two hop banks. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class63

open Class38 Class56

attribute [local instance] circleHaarMeasureSpace

def axialTraceWeight (r : ℤ) : ℝ :=
  if r = -4 ∨ r = 3 then 39/20 else 67/50

theorem axialTraceWeight_pos (r : ℤ) : 0 < axialTraceWeight r := by
  unfold axialTraceWeight
  split <;> norm_num

def weightedAxialTrace (F : Finset ℤ) (w : ℤ → ℝ) : CellL2 →L[ℂ] CellL2 :=
  ∑ r ∈ F, (w r : ℂ) • axialL2Projection r

private theorem value_eq_of_coeffs {f g : CellL2} (h : ∀ n, mFourierCoeff f n = mFourierCoeff g n) :
    f = g := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simpa only [mFourierBasis_repr] using h n

theorem weightedAxialTrace_coeff (F : Finset ℤ) (w : ℤ → ℝ) (f : CellL2) (n : Index) :
    mFourierCoeff (weightedAxialTrace F w f) n =
      if n 0 ∈ F then (w (n 0) : ℂ)*mFourierCoeff f n else 0 := by
  rw [weightedAxialTrace,sum_apply,← coefficientCLM_apply,map_sum]
  have h (r : ℤ) : coefficientCLM n (((w r : ℂ) • axialL2Projection r) f) =
      if n 0 = r then (w r : ℂ)*mFourierCoeff f n else 0 := by
    rw [smul_apply,map_smul,smul_eq_mul,coefficientCLM_apply,axialL2Projection_coeff]
    split_ifs <;> simp
  simp only [h,Finset.sum_ite_eq]

theorem weightedAxialTrace_adjoint (F : Finset ℤ) (w : ℤ → ℝ) :
    (weightedAxialTrace F w).adjoint = weightedAxialTrace F w := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  change inner ℂ (weightedAxialTrace F w f) g = inner ℂ f (weightedAxialTrace F w g)
  simp only [weightedAxialTrace,sum_apply,smul_apply,sum_inner,inner_sum,inner_smul_left,
    inner_smul_right,Complex.conj_ofReal,axialL2Projection_inner]

def tailTraceSqrt : CellL2 →L[ℂ] CellL2 := weightedAxialTrace tailBoundaryAxialRows
  (fun r => Real.sqrt (axialTraceWeight r))

def tailTraceInvSqrt : CellL2 →L[ℂ] CellL2 := weightedAxialTrace tailBoundaryAxialRows
  (fun r => (Real.sqrt (axialTraceWeight r))⁻¹)

theorem tailTraceSqrt_inv_apply (f : CellL2) :
    tailTraceSqrt (tailTraceInvSqrt f) = finiteAxialTrace tailBoundaryAxialRows f := by
  apply value_eq_of_coeffs
  intro n
  have hn : ((Real.sqrt (axialTraceWeight (n 0))) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (axialTraceWeight_pos _)).ne'
  by_cases h : n 0 ∈ tailBoundaryAxialRows <;>
    simp [tailTraceSqrt,tailTraceInvSqrt,weightedAxialTrace_coeff,finiteAxialTrace_coeff,h,hn]

theorem tailTraceInvSqrt_sqrt_apply (f : CellL2) :
    tailTraceInvSqrt (tailTraceSqrt f) = finiteAxialTrace tailBoundaryAxialRows f := by
  apply value_eq_of_coeffs
  intro n
  have hn : ((Real.sqrt (axialTraceWeight (n 0))) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (axialTraceWeight_pos _)).ne'
  by_cases h : n 0 ∈ tailBoundaryAxialRows <;>
    simp [tailTraceSqrt,tailTraceInvSqrt,weightedAxialTrace_coeff,finiteAxialTrace_coeff,h,hn]

private theorem leftBoundaryBank_trace (f : CellL2) :
    leftBoundaryBank (finiteAxialTrace tailBoundaryAxialRows f) = leftBoundaryBank f := by
  simp only [axialBoundaryBank,sum_apply]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro m hm
  simp only [normalizedReferenceHop,finiteAxialHop,smul_apply,ContinuousLinearMap.comp_apply,
    axialL2Projection_finiteAxialTrace,ite_eq_left hm]

private theorem trace_rightBoundaryBank (f : CellL2) :
    finiteAxialTrace tailBoundaryAxialRows (rightBoundaryBank f) = rightBoundaryBank f := by
  simp only [axialBoundaryBank,sum_apply,map_sum]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro m hm
  simp only [normalizedReferenceHop,finiteAxialHop,smul_apply,ContinuousLinearMap.comp_apply,map_smul,
    finiteAxialTrace_axialL2Projection,ite_eq_left hr]

/-- The literal weighted boundary trace on the form graph. -/
def graphTailTrace : formGraph 0 →L[ℂ] CellL2 := tailTraceSqrt.comp (formGraphValue 0)

def normalizedLeftBoundary : CellL2 →L[ℂ] formGraph 0 :=
  (formGraphValue 0).adjoint.comp (leftBoundaryBank.comp tailTraceInvSqrt)

def normalizedRightBoundary : formGraph 0 →L[ℂ] CellL2 :=
  tailTraceInvSqrt.comp (rightBoundaryBank.comp (formGraphValue 0))

theorem leftBoundary_exact_factor : leftBoundaryOnGraph = normalizedLeftBoundary.comp graphTailTrace := by
  apply ContinuousLinearMap.ext
  intro u
  simp only [leftBoundaryOnGraph,boundaryBankOnGraph,normalizedLeftBoundary,graphTailTrace,
    ContinuousLinearMap.comp_apply,tailTraceInvSqrt_sqrt_apply,leftBoundaryBank_trace]

theorem rightBoundary_exact_factor : rightBoundaryOnGraph = graphTailTrace.adjoint.comp normalizedRightBoundary := by
  apply ContinuousLinearMap.ext
  intro u
  have hAdj : tailTraceSqrt.adjoint = tailTraceSqrt := weightedAxialTrace_adjoint _ _
  simp only [rightBoundaryOnGraph,boundaryBankOnGraph,graphTailTrace,normalizedRightBoundary,
    ContinuousLinearMap.adjoint_comp,hAdj,ContinuousLinearMap.comp_apply,tailTraceSqrt_inv_apply,
    trace_rightBoundaryBank]

end PeriodicAcoustic.Class63
