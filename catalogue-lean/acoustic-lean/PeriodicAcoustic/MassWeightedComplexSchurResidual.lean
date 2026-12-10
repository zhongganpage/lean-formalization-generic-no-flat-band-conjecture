import PeriodicAcoustic.LowMassCoordinates
import PeriodicAcoustic.WeightedComplexSchurResidual

/-! The two-sided residual certificate in physical low-mass coordinates
and normalized, Fourier-weighted exterior coordinates. -/

noncomputable section

open UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.ComplexResidual

attribute [local instance] circleHaarMeasureSpace

private theorem mass_normalized_pair_solution {P X Y : Type*}
    [NormedAddCommGroup P] [InnerProductSpace ℂ P] [CompleteSpace P]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (A : X →L[ℂ] X) (B : Y →L[ℂ] X) (C : X →L[ℂ] Y) (T : Y →L[ℂ] Y)
    (L : P ≃L[ℂ] X) (J : Y ≃L[ℂ] Y) (x : X) (y : Y) (hx : A x + B y = 0) (hy : C x + T y = 0) :
    let Lmap := L.toContinuousLinearMap
    let Jmap := J.toContinuousLinearMap
    ((Lmap.adjoint.comp (A.comp Lmap)) (L.symm x) + (Lmap.adjoint.comp (B.comp Jmap)) (J.symm y),
      (Jmap.adjoint.comp (C.comp Lmap)) (L.symm x) + (Jmap.adjoint.comp (T.comp Jmap)) (J.symm y)) = 0 := by
  apply Prod.ext
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, Prod.fst_zero]
    rw [← map_add, hx, map_zero]
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, Prod.snd_zero]
    rw [← map_add, hy, map_zero]

private theorem no_nonzero_of_mass_residual_bound {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (A : X →L[ℂ] X) (B : Y →L[ℂ] X) (C : X →L[ℂ] Y) (D : Y ≃L[ℂ] Y)
    (XR : X →L[ℂ] Y) (XL : Y →L[ℂ] X) {m : ℝ} (hInv : ‖D.symm.toContinuousLinearMap‖ ≤ 1)
    (htrial : ∀ v, m * ‖v‖ ≤ ‖Schur.trialEffective A B C D XR XL v‖)
    (hstrict : ‖Schur.leftResidual B D XL‖ * ‖Schur.rightResidual C D XR‖ < m) :
    ¬ ∃ v : X × Y, v ≠ 0 ∧ (A v.1 + B v.2, C v.1 + D v.2) = 0 := by
  apply Schur.no_nonzero_block_solution_of_residual A B C D XR XL htrial
  calc
    _ ≤ (‖Schur.leftResidual B D XL‖ * 1) * ‖Schur.rightResidual C D XR‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hInv (norm_nonneg _)) (norm_nonneg _)
    _ < m := by simpa only [mul_one] using hstrict

variable (A : Field) (hA : BoundedField A) (E : ℝ) (z : Fin 3 → ℂ) (S : Finset Index)

private abbrev lowMassChartAdjoint : lowGraph 0 S →L[ℂ] EuclideanSpace ℂ S :=
  ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := EuclideanSpace ℂ S) (F := lowGraph 0 S)
    (lowMassChart S).toContinuousLinearMap

/-- The retained block in Euclidean Fourier mass coordinates. -/
def massWeightedLowBlock : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S :=
  (lowMassChartAdjoint S).comp ((lowBlock A hA E z S).comp (lowMassChart S).toContinuousLinearMap)

/-- Coupling from the weighted exterior to the Euclidean low space. -/
def massWeightedUpperBlock (W : ComparableFourierWeight) : exteriorGraph 0 S →L[ℂ] EuclideanSpace ℂ S :=
  (lowMassChartAdjoint S).comp (weightedUpperBlock W A hA E z S)

/-- Coupling from the Euclidean low space to the weighted exterior. -/
def massWeightedLowerBlock (W : ComparableFourierWeight) : EuclideanSpace ℂ S →L[ℂ] exteriorGraph 0 S :=
  (weightedLowerBlock W A hA E z S).comp (lowMassChart S).toContinuousLinearMap

/-- The two-sided test uses the Euclidean norm on the retained low Fourier
coefficients and the normalized Hilbert norm on the exterior. -/
def MassWeightedPasses (W : ComparableFourierWeight) (XR : EuclideanSpace ℂ S →L[ℂ] exteriorGraph 0 S)
    (XL : exteriorGraph 0 S →L[ℂ] EuclideanSpace ℂ S) (m : ℝ) : Prop :=
  let U := massWeightedUpperBlock A hA E z S W
  let V := massWeightedLowerBlock A hA E z S W
  let T := weightedExteriorCompression W A hA E z S
  let Γ := massWeightedLowBlock A hA E z S - U.comp XR - XL.comp V + XL.comp (T.comp XR)
  (∀ v, m * ‖v‖ ≤ ‖Γ v‖) ∧ ‖U - XL.comp T‖ * ‖V - T.comp XR‖ < m

set_option maxHeartbeats 1800000 in
/-- The mass-normalized test with a unit exterior inverse excludes the
specified complex phase. -/
theorem not_complexPresent_of_massWeightedResidual (W : ComparableFourierWeight)
    (D : exteriorGraph 0 S ≃L[ℂ] exteriorGraph 0 S)
    (hD : D.toContinuousLinearMap = weightedExteriorCompression W A hA E z S)
    (hInv : ‖D.symm.toContinuousLinearMap‖ ≤ 1)
    (XR : EuclideanSpace ℂ S →L[ℂ] exteriorGraph 0 S) (XL : exteriorGraph 0 S →L[ℂ] EuclideanSpace ℂ S)
    {m : ℝ} (hpasses : MassWeightedPasses A hA E z S W XR XL m) : ¬ ComplexPresent A hA E z := by
  let ne := (Submodule.innerProductSpace (exteriorGraph 0 S)).toNormedSpace
  let G := formGraphSplit 0 S
  let L := lowMassChart S
  let J := W.exteriorChart S
  let Al := lowBlock A hA E z S
  let Bl := upperBlock A hA E z S
  let Cl := lowerBlock A hA E z S
  let Tl := complexExteriorCompression A hA E z S
  let Am := massWeightedLowBlock A hA E z S
  let U := massWeightedUpperBlock A hA E z S W
  let V := massWeightedLowerBlock A hA E z S W
  have hcert : ¬ ∃ v : EuclideanSpace ℂ S × exteriorGraph 0 S,
      v ≠ 0 ∧ (Am v.1 + U v.2, V v.1 + D v.2) = 0 := by
    apply @no_nonzero_of_mass_residual_bound _ _ _ _ _ ne Am U V D XR XL m hInv
    · unfold Schur.trialEffective
      rw [hD]
      exact hpasses.1
    · unfold Schur.leftResidual Schur.rightResidual
      rw [hD]
      exact hpasses.2
  have hsplit (v : lowGraph 0 S × exteriorGraph 0 S) :
      G.symm (complexFormPencil A hA E z (G v)) = (Al v.1 + Bl v.2, Cl v.1 + Tl v.2) := by
    apply Prod.ext <;>
      simp only [G, Al, Bl, Cl, Tl, lowBlock, upperBlock, lowerBlock, complexExteriorCompression,
        formGraphSplit_symm_fst, formGraphSplit_symm_snd, formGraphSplit_apply, ContinuousLinearMap.comp_apply,
        Submodule.subtypeL_apply, map_add, Prod.fst_add, Prod.snd_add]
  rintro ⟨u, hu, hz⟩
  let x := (G.symm u).1
  let y := (G.symm u).2
  have hraw : (Al x + Bl y, Cl x + Tl y) = 0 := by
    change (Al (G.symm u).1 + Bl (G.symm u).2, Cl (G.symm u).1 + Tl (G.symm u).2) = 0
    rw [← hsplit, G.apply_symm_apply, hz, map_zero]
  apply hcert
  refine ⟨(L.symm x, J.symm y), ?_, ?_⟩
  · intro hzero
    have hx : x = 0 := L.symm.map_eq_zero_iff.mp (congrArg Prod.fst hzero)
    have hy : y = 0 := J.symm.map_eq_zero_iff.mp (congrArg Prod.snd hzero)
    exact hu (G.symm.map_eq_zero_iff.mp (Prod.ext hx hy))
  · have hDv : D (J.symm y) = weightedExteriorCompression W A hA E z S (J.symm y) :=
      DFunLike.congr_fun hD _
    change (Am (L.symm x) + U (J.symm y), V (L.symm x) + D (J.symm y)) = 0
    have hpair := @mass_normalized_pair_solution (EuclideanSpace ℂ S) (lowGraph 0 S) (exteriorGraph 0 S)
      _ _ _ _ (Submodule.innerProductSpace (lowGraph 0 S)) _ _
      (Submodule.innerProductSpace (exteriorGraph 0 S)) _ Al Bl Cl Tl L J x y
      (congrArg Prod.fst hraw) (congrArg Prod.snd hraw)
    change (Am (L.symm x) + U (J.symm y),
      V (L.symm x) + weightedExteriorCompression W A hA E z S (J.symm y)) = 0 at hpair
    exact (congrArg (fun t => (Am (L.symm x) + U (J.symm y), V (L.symm x) + t)) hDv).trans hpair

/-- Class 64 pointwise soundness in the physical low-mass norm and the
sharp exterior norm. -/
theorem not_flat_of_sharpMassWeightedResidual (W : ComparableFourierWeight) (hs : ∀ x i j, A x i j = A x j i)
    {a B h : ℝ} (ha : 0 < a) (hell : RealElliptic A a) (k b : Phase)
    (hB : ∀ x, imaginaryPhaseQuadratic A b x ≤ B) (hE : E ≤ h)
    (hW : ∀ n ∉ S, W.weight n = sharpExteriorFourierWeight a k B h n)
    (XR : EuclideanSpace ℂ S →L[ℂ] exteriorGraph 0 S) (XL : exteriorGraph 0 S →L[ℂ] EuclideanSpace ℂ S)
    {m : ℝ} (hpasses : MassWeightedPasses A hA E (phaseWithImaginaryPart k b) S W XR XL m) : ¬ Flat A E := by
  obtain ⟨D, hD, hInv⟩ := weightedExteriorCompression_inverse_bound W A hA hs hell k b hB hE S hW
  intro hflat
  exact not_complexPresent_of_massWeightedResidual A hA E (phaseWithImaginaryPart k b) S W
    D hD hInv XR XL hpasses ((flat_iff_complex_persistence A hA a ha hell E).mp hflat (phaseWithImaginaryPart k b))

end PeriodicAcoustic.ComplexResidual
