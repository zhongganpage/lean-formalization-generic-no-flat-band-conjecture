import PeriodicAcoustic.ComplexSchurResidual
import PeriodicAcoustic.SharpComplexFourierWeight

/-! The normalized exterior inverse of norm at most one gives the
two-sided Schur certificate in the weighted exterior coordinates. -/

noncomputable section

open UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.ComplexResidual

attribute [local instance] circleHaarMeasureSpace

private theorem no_nonzero_of_residual_unit_bound {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (A : X →L[ℂ] X) (B : Y →L[ℂ] X) (C : X →L[ℂ] Y) (D : Y ≃L[ℂ] Y)
    (XR : X →L[ℂ] Y) (XL : Y →L[ℂ] X) {m : ℝ}
    (hD : ‖D.symm.toContinuousLinearMap‖ ≤ 1)
    (htrial : ∀ v, m * ‖v‖ ≤ ‖Schur.trialEffective A B C D XR XL v‖)
    (hstrict : ‖Schur.leftResidual B D XL‖ * ‖Schur.rightResidual C D XR‖ < m) :
    ¬ ∃ v : X × Y, v ≠ 0 ∧ (A v.1 + B v.2, C v.1 + D v.2) = 0 := by
  apply Schur.no_nonzero_block_solution_of_residual A B C D XR XL htrial
  calc
    _ ≤ (‖Schur.leftResidual B D XL‖ * 1) * ‖Schur.rightResidual C D XR‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD (norm_nonneg _)) (norm_nonneg _)
    _ < m := by simpa only [mul_one] using hstrict

private theorem normalized_pair_solution {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (A : X →L[ℂ] X) (B : Y →L[ℂ] X) (C : X →L[ℂ] Y) (T : Y →L[ℂ] Y)
    (J : Y ≃L[ℂ] Y) (x : X) (y : Y) (hx : A x + B y = 0) (hy : C x + T y = 0) :
    let Jmap := J.toContinuousLinearMap
    (A x + (B.comp Jmap) (J.symm y),
      (Jmap.adjoint.comp C) x + (Jmap.adjoint.comp (T.comp Jmap)) (J.symm y)) = 0 := by
  apply Prod.ext
  · simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, Prod.fst_zero] using hx
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, Prod.snd_zero]
    rw [← map_add, hy, map_zero]

variable (W : ComparableFourierWeight) (A : Field) (hA : BoundedField A)
  (E : ℝ) (z : Fin 3 → ℂ) (S : Finset Index)

/-- The coupling from the normalized exterior to the low graph space. -/
def weightedUpperBlock : exteriorGraph 0 S →L[ℂ] lowGraph 0 S :=
  (upperBlock A hA E z S).comp (W.exteriorChart S).toContinuousLinearMap

/-- The coupling from the low graph space to the normalized exterior. -/
def weightedLowerBlock : lowGraph 0 S →L[ℂ] exteriorGraph 0 S :=
  (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := exteriorGraph 0 S) (F := exteriorGraph 0 S)
    (W.exteriorChart S).toContinuousLinearMap).comp (lowerBlock A hA E z S)

/-- Trial margin and residual product in the weighted exterior chart.
The low block keeps the fixed low graph norm. This test uses the unit
exterior inverse bound and involves no choice of the inverse. -/
def WeightedPasses (XR : lowGraph 0 S →L[ℂ] exteriorGraph 0 S)
    (XL : exteriorGraph 0 S →L[ℂ] lowGraph 0 S) (m : ℝ) : Prop :=
  let U := weightedUpperBlock W A hA E z S
  let V := weightedLowerBlock W A hA E z S
  let T := weightedExteriorCompression W A hA E z S
  let Γ := lowBlock A hA E z S - U.comp XR - XL.comp V + XL.comp (T.comp XR)
  (∀ v, m * ‖v‖ ≤ ‖Γ v‖) ∧ ‖U - XL.comp T‖ * ‖V - T.comp XR‖ < m

set_option maxHeartbeats 1800000 in
/-- A passing weighted residual with unit exterior bound excludes the
specified complex phase from the physical fibre spectrum. -/
theorem not_complexPresent_of_weightedResidual (D : exteriorGraph 0 S ≃L[ℂ] exteriorGraph 0 S)
    (hD : D.toContinuousLinearMap = weightedExteriorCompression W A hA E z S)
    (hInv : ‖D.symm.toContinuousLinearMap‖ ≤ 1)
    (XR : lowGraph 0 S →L[ℂ] exteriorGraph 0 S) (XL : exteriorGraph 0 S →L[ℂ] lowGraph 0 S)
    {m : ℝ} (hpasses : WeightedPasses W A hA E z S XR XL m) : ¬ ComplexPresent A hA E z := by
  let nl := (Submodule.innerProductSpace (lowGraph 0 S)).toNormedSpace
  let ne := (Submodule.innerProductSpace (exteriorGraph 0 S)).toNormedSpace
  let L := formGraphSplit 0 S
  let J := W.exteriorChart S
  let Al := lowBlock A hA E z S
  let Bl := upperBlock A hA E z S
  let Cl := lowerBlock A hA E z S
  let Tl := complexExteriorCompression A hA E z S
  let U := weightedUpperBlock W A hA E z S
  let V := weightedLowerBlock W A hA E z S
  have hcert : ¬ ∃ v : lowGraph 0 S × exteriorGraph 0 S,
      v ≠ 0 ∧ (Al v.1 + U v.2, V v.1 + D v.2) = 0 := by
    apply @no_nonzero_of_residual_unit_bound _ _ _ nl _ ne Al U V D XR XL m hInv
    · unfold Schur.trialEffective
      rw [hD]
      exact hpasses.1
    · unfold Schur.leftResidual Schur.rightResidual
      rw [hD]
      exact hpasses.2
  have hsplit (v : lowGraph 0 S × exteriorGraph 0 S) :
      L.symm (complexFormPencil A hA E z (L v)) = (Al v.1 + Bl v.2, Cl v.1 + Tl v.2) := by
    apply Prod.ext <;>
      simp only [L, Al, Bl, Cl, Tl, lowBlock, upperBlock, lowerBlock, complexExteriorCompression,
        formGraphSplit_symm_fst, formGraphSplit_symm_snd, formGraphSplit_apply, ContinuousLinearMap.comp_apply,
        Submodule.subtypeL_apply, map_add, Prod.fst_add, Prod.snd_add]
  rintro ⟨u, hu, hz⟩
  let x := (L.symm u).1
  let y := (L.symm u).2
  have hraw : (Al x + Bl y, Cl x + Tl y) = 0 := by
    change (Al (L.symm u).1 + Bl (L.symm u).2, Cl (L.symm u).1 + Tl (L.symm u).2) = 0
    rw [← hsplit, L.apply_symm_apply, hz, map_zero]
  apply hcert
  refine ⟨(x, J.symm y), ?_, ?_⟩
  · intro hzero
    have hx : x = 0 := congrArg Prod.fst hzero
    have hy : y = 0 := J.symm.map_eq_zero_iff.mp (congrArg Prod.snd hzero)
    exact hu (L.symm.map_eq_zero_iff.mp (Prod.ext hx hy))
  · have hDv : D (J.symm y) = weightedExteriorCompression W A hA E z S (J.symm y) :=
      DFunLike.congr_fun hD _
    change (Al x + U (J.symm y), V x + D (J.symm y)) = 0
    have hpair := @normalized_pair_solution (lowGraph 0 S) (exteriorGraph 0 S) _ nl _
      (Submodule.innerProductSpace (exteriorGraph 0 S)) _ Al Bl Cl Tl J x y
      (congrArg Prod.fst hraw) (congrArg Prod.snd hraw)
    change (Al x + U (J.symm y), V x + weightedExteriorCompression W A hA E z S (J.symm y)) = 0 at hpair
    exact (congrArg (fun t => (Al x + U (J.symm y), V x + t)) hDv).trans hpair

/-- The sharp exterior weights and a passing two-sided residual at one
complex phase give a no-flat-energy certificate. -/
theorem not_flat_of_sharpWeightedResidual (hs : ∀ x i j, A x i j = A x j i)
    {a B h : ℝ} (ha : 0 < a) (hell : RealElliptic A a) (k b : Phase)
    (hB : ∀ x, imaginaryPhaseQuadratic A b x ≤ B) (hE : E ≤ h)
    (hW : ∀ n ∉ S, W.weight n = sharpExteriorFourierWeight a k B h n)
    (XR : lowGraph 0 S →L[ℂ] exteriorGraph 0 S) (XL : exteriorGraph 0 S →L[ℂ] lowGraph 0 S)
    {m : ℝ} (hpasses : WeightedPasses W A hA E (phaseWithImaginaryPart k b) S XR XL m) : ¬ Flat A E := by
  obtain ⟨D, hD, hInv⟩ := weightedExteriorCompression_inverse_bound W A hA hs hell k b hB hE S hW
  intro hflat
  exact not_complexPresent_of_weightedResidual W A hA E (phaseWithImaginaryPart k b) S
    D hD hInv XR XL hpasses ((flat_iff_complex_persistence A hA a ha hell E).mp hflat (phaseWithImaginaryPart k b))

end PeriodicAcoustic.ComplexResidual
