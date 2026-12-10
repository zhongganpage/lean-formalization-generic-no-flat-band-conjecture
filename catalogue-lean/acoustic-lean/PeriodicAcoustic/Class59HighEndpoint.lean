import PeriodicAcoustic.Class59PositiveTail
import PeriodicAcoustic.Class59KernelResidual
import PeriodicAcoustic.Class59RetainedDirectionalCaps

/-! The literal Fourier coefficient estimates reduce the high-energy
endpoint to three retained material form comparisons and the physical
signed lower bound. -/

noncomputable section

open Set UnitAddTorus
open scoped BigOperators InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Class59

theorem retainedConstantBlock_adjoint : retainedConstantBlock.adjoint = retainedConstantBlock := by
  have hraw : ∀ i j : RetainedRow,
      retainedSignedCoefficient 0 i j = star (retainedSignedCoefficient 0 j i) := by
    decide +kernel
  have hC : star (retainedComplexCoefficient 0) = retainedComplexCoefficient 0 := by
    ext i j
    change conj (GaussianRat.toComplex (retainedSignedCoefficient 0 j i)) =
      GaussianRat.toComplex (retainedSignedCoefficient 0 i j)
    rw [hraw i j, GaussianRat.toComplex_star]
  change star (Matrix.toEuclideanCLM (n := RetainedRow) (𝕜 := ℂ)
    (retainedComplexCoefficient 0)) = _
  rw [← map_star, hC]
  rfl

/-- The endpoint with actual Fourier blocks. The open analytic inputs
are the mean/line bounds, the low compression bound, and the signed
lower estimate on the normalized physical kernel. -/
theorem normalizedKernel_eq_zero_of_retainedComparisons
    (e : ℝ) (β : TransversePhase) (he : (comparisonCutoff : ℝ) ≤ e)
    (hMean : ∀ v : RetainedBlocks,
      retainedGapForm v ≤ (⟪transverseDiagonalBlock retainedConstantBlock v,v⟫_ℂ).re)
    (hLine : ∀ q (v : RetainedBlocks),
      retainedGapForm v ≤ (⟪retainedLineFourierOperator q v,v⟫_ℂ).re)
    (hLow : ∀ w : RetainedBlocks, -lowNegativeAllowance w ≤ (⟪retainedFourierOperator w,w⟫_ℂ).re)
    (u : formGraph 0) (hu : normalizedPencil e β u = 0)
    (hSigned : (⟪retainedFourierOperator (retainedPhysicalFourier (formGraphValue 0 u)),
         retainedPhysicalFourier (formGraphValue 0 u)⟫_ℂ).re +
         axialExteriorTail 4 (formGraphValue 0 u) ≤ 0) :
    u = 0 := by
  let f := formGraphValue 0 u
  let v := retainedPhysicalFourier f
  let z := axialPairNorm f
  have hdom := retainedPhysicalFourier_freeDomain_of_kernel e β u hu
  have hB := retainedPhysicalFourier_freeResidual_pair_norm_le e β u hu
  have hM := retainedMaterial_pairing_ge β e he retainedConstantBlock retainedConstantBlock_adjoint
    retainedDirectionalBlock retainedDirectionalBlock_pairCaps hMean hLine v hdom z
    (fun i => (retainedPhysicalFourier_pair_norm f i).le) hB hLow
  change retainedGapForm v - errorForm z ≤ (⟪retainedFourierOperator v,v⟫_ℂ).re at hM
  have hs := summable_axialTailTerm u
  have hG := retainedGapForm_add_tail f hs
  have hFull : gapForm z - errorForm z + axialExteriorTail 6 f ≤ 0 := by
    change (⟪retainedFourierOperator v,v⟫_ℂ).re + axialExteriorTail 4 f ≤ 0 at hSigned
    change retainedGapForm v + axialExteriorTail 4 f = gapForm z + axialExteriorTail 6 f at hG
    linarith only [hSigned, hM, hG]
  have hzero : f = 0 :=
    physicalValue_eq_zero_of_signedComparison f (axialExteriorTail_nonneg 6 f) rfl hFull
      (fun n hn => axialTailTerm_le_exterior hs 6 n hn)
  exact formGraph_zero_of_value_zero 0 u hzero

theorem normalizedPencil_injective_of_retainedComparisons
    (e : ℝ) (β : TransversePhase) (he : (comparisonCutoff : ℝ) ≤ e)
    (hMean : ∀ v : RetainedBlocks,
      retainedGapForm v ≤ (⟪transverseDiagonalBlock retainedConstantBlock v,v⟫_ℂ).re)
    (hLine : ∀ q (v : RetainedBlocks),
      retainedGapForm v ≤ (⟪retainedLineFourierOperator q v,v⟫_ℂ).re)
    (hLow : ∀ w : RetainedBlocks, -lowNegativeAllowance w ≤ (⟪retainedFourierOperator w,w⟫_ℂ).re)
    (hSigned : ∀ u : formGraph 0, normalizedPencil e β u = 0 →
      (⟪retainedFourierOperator (retainedPhysicalFourier (formGraphValue 0 u)),
         retainedPhysicalFourier (formGraphValue 0 u)⟫_ℂ).re +
         axialExteriorTail 4 (formGraphValue 0 u) ≤ 0) :
    Function.Injective (normalizedPencil e β) := by
  intro u v huv
  apply sub_eq_zero.mp
  have h : normalizedPencil e β (u-v) = 0 := by rw [map_sub, huv, sub_self]
  exact normalizedKernel_eq_zero_of_retainedComparisons e β he hMean hLine hLow (u-v) h (hSigned _ h)

theorem not_flat_of_normalizedPencil_injective (e : ℝ) (β : TransversePhase)
    (h : Function.Injective (normalizedPencil e β)) :
    ¬ Flat Class49.tensor.field (Class56.physicalScale*e) := by
  apply not_flat_of_complex_injective _ Class49.tensor.boundedField (1/50) (by norm_num)
    Class49.elliptic _ (normalizedPhase β)
  intro u v huv
  apply h
  simp only [normalizedPencil, smul_apply, huv]

theorem noFlatOn_comparisonCutoff_of_injective_witnesses
    (h : ∀ e : ℝ, (comparisonCutoff : ℝ) ≤ e →
      ∃ β : TransversePhase, Function.Injective (normalizedPencil e β)) :
    NoFlatOn Class49.tensor.field (Ici (2233052*Real.pi^2)) := by
  apply (noFlatOn_iff_not_flat _ _).mpr
  intro E hE
  let e := E / Class56.physicalScale
  have he : (comparisonCutoff : ℝ) ≤ e :=
    (comparisonCutoff_physical E).mpr hE
  obtain ⟨β, hβ⟩ := h e he
  have hScale : Class56.physicalScale * e = E := by
    dsimp [e]
    field_simp [Class56.physicalScale_pos.ne']
  rw [← hScale]
  exact not_flat_of_normalizedPencil_injective e β hβ

end PeriodicAcoustic.Class59
