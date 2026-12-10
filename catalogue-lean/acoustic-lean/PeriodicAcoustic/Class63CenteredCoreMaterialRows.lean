import PeriodicAcoustic.Class63CenteredCoreSupport
import PeriodicAcoustic.Class56PhysicalBandRows

/-! The bounded part of the strong row equation is the literal
four-row core bank plus the signed center correction. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class63

open Class37 Class38 Class43 Class56 Class59

attribute [local instance] circleHaarMeasureSpace

def coreAxialBank : CellL2 →L[ℂ] CellL2 := axialBoundaryBank coreAxialRows coreAxialRows

private def literalNormalizedBand : CellL2 →L[ℂ] CellL2 :=
  ((physicalScale:ℂ)⁻¹) • finiteDegreeAxialRowCoupling 3 2 sourceAxialHeight Class49.alpha Class49.rawSign_alpha_continuous

private theorem axialProjection_normalizedHop (r a b : ℤ) (f : CellL2) :
    axialL2Projection r (normalizedReferenceHop a b f) =
      if r = a then normalizedReferenceHop a b f else 0 := by
  rw [normalizedReferenceHop,smul_apply,map_smul]
  change ((physicalScale:ℂ)⁻¹) •
    ((axialL2Projection r).comp (finiteAxialHop Class49.alpha Class49.rawSign_alpha_continuous sourceAxialHeight a b)) f = _
  rw [axialProjection_comp_finiteAxialHop]
  by_cases h : r = a
  · simp only [h,ite_true]
    rfl
  · simp [h]

theorem axialProjection_axialBoundaryBank (F G : Finset ℤ) (r : ℤ) (f : CellL2) :
    axialL2Projection r (axialBoundaryBank F G f) = if r ∈ F then ∑ b ∈ G, normalizedReferenceHop r b f else 0 := by
  simp only [axialBoundaryBank,sum_apply,map_sum,axialProjection_normalizedHop]
  have h (a : ℤ) : (∑ b ∈ G, if r = a then normalizedReferenceHop a b f else 0) =
      if r = a then (∑ b ∈ G, normalizedReferenceHop r b f) else 0 := by
    by_cases h : r = a <;> simp [h]
  simp_rw [h]
  simp only [Finset.sum_ite_eq]

private theorem physicalCoreSupport_trace (u : formGraph 0) (hu : coreGraphProjection u = u) :
    finiteAxialTrace coreAxialRows (formGraphValue 0 u) = formGraphValue 0 u := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  have h := coreGraphProjection_coeff u n
  rw [hu] at h
  simpa only [mFourierBasis_repr,finiteAxialTrace_coeff] using h.symm

private theorem literalNormalizedBand_coreAxialRow_eq (u : formGraph 0) (hu : coreGraphProjection u = u)
    (r : ℤ) (hr : r ∈ coreAxialRows) :
    axialL2Projection r (literalNormalizedBand (formGraphValue 0 u)) =
      axialL2Projection r (coreAxialBank (formGraphValue 0 u)) := by
  let f := formGraphValue 0 u
  have hrc : r ∈ crossingReferenceRows := by
    rw [mem_coreAxialRows] at hr
    rw [crossingReferenceRows,Finset.mem_Icc]
    omega
  have hR := congrArg (fun A : CellL2 →L[ℂ] CellL2 => A f) (normalizedLiteralBandRow_eq_sum sourceAxialHeight r hrc)
  change axialL2Projection r (literalNormalizedBand f) =
    (∑ m ∈ tenReferenceRows, normalizedReferenceHop r m) f at hR
  rw [hR,sum_apply,coreAxialBank,axialProjection_axialBoundaryBank,ite_eq_left hr]
  symm
  have hSub : coreAxialRows ⊆ tenReferenceRows := by
    intro m hm
    rw [mem_coreAxialRows] at hm
    rw [tenReferenceRows,Finset.mem_Icc]
    omega
  apply Finset.sum_subset hSub
  intro m _ hm
  have hf := physicalCoreSupport_trace u hu
  change finiteAxialTrace coreAxialRows f = f at hf
  have hz : axialL2Projection m f = 0 := by
    nth_rw 1 [← hf]
    exact (axialL2Projection_finiteAxialTrace coreAxialRows m f).trans (ite_eq_right hm)
  dsimp [f] at hz
  simp only [normalizedReferenceHop,finiteAxialHop,smul_apply,ContinuousLinearMap.comp_apply,hz,map_zero,smul_zero]

theorem centeredRowForcing_coeff_core (u : formGraph 0) (f : CellL2) (hu : coreGraphProjection u = u)
    (n : Index) (hn : n 0 ∈ coreAxialRows) : mFourierCoeff (centeredRowForcing u f) n =
      mFourierCoeff (f-(coreAxialBank (formGraphValue 0 u)+centeredValueCorrection u)) n := by
  let v := formGraphValue 0 u
  have hBand := congrArg (fun f : CellL2 => mFourierCoeff f n) (literalNormalizedBand_coreAxialRow_eq u hu (n 0) hn)
  simp only [axialL2Projection_coeff,ite_true] at hBand
  have ht : n 0 ∉ tailBoundaryAxialRows := by
    rw [mem_coreAxialRows] at hn
    rw [mem_tailBoundaryAxialRows]
    omega
  have hRight := congrArg (fun f : CellL2 => mFourierCoeff f n)
    (axialProjection_axialBoundaryBank tailBoundaryAxialRows coreAxialRows (n 0) v)
  simp only [axialL2Projection_coeff,ite_true,ite_eq_right ht] at hRight
  change mFourierCoeff (f-centeredValueCorrection u+rightBoundaryBank v-literalNormalizedBand v) n = _
  simp only [← coefficientCLM_apply,map_add,map_sub]
  simp only [coefficientCLM_apply]
  have hz : mFourierCoeff (0:CellL2) n = 0 := by rw [← coefficientCLM_apply n,map_zero]
  rw [hBand,hRight,hz]
  abel

/-- The strong center equation is the free kinetic action plus exactly
the physical bounded core material and the centered boundary insertion. -/
theorem literalCentered_full_core_row_equation (e : ℝ) (β : Fin 2 → ℝ)
    (u : formGraph 0) (f : CellL2) (hu : coreGraphProjection u = u)
    (h : literalCenteredCoreReference e β u = (formGraphValue 0).adjoint f)
    (i : Fin 4) (m : TransverseMode) :
    ((freeTransverseEnergy 1 1 β m-e:ℝ):ℂ)*coreFourierRows (formGraphValue 0 u) i m+
      coreFourierRows (coreAxialBank (formGraphValue 0 u)+centeredValueCorrection u) i m =
      coreFourierRows f i m := by
  have hRow := literalCentered_weak_row_equation e β u f hu h i m
  let n : Index := Fin.cons (coreAxialLabel i) m
  have hn : n 0 ∈ coreAxialRows := (coreAxialLabel_mem_rows _).mpr ⟨i,rfl⟩
  simp only [physicalFourierRowsCLM_apply] at hRow ⊢
  rw [hRow,centeredRowForcing_coeff_core u f hu n hn,← coefficientCLM_apply n,map_sub]
  simp only [coefficientCLM_apply,n,sub_add_cancel]

end PeriodicAcoustic.Class63
