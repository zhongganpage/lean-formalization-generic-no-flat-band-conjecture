import Mathlib.LinearAlgebra.Matrix.ToLin
import PeriodicAcoustic.MassWeightedComplexSchurResidual
import PeriodicAcoustic.WeightedTestedRows

/-! Raw physical Fourier trials and their normalized Schur residuals. -/

noncomputable section

open ContinuousLinearMap UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.ComplexResidual

attribute [local instance] circleHaarMeasureSpace

section BlockAlgebra

variable {X Y H : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace X] in
private theorem right_residual_factor (P : H →L[ℂ] H) (L : X →L[ℂ] H)
    (J : Y →L[ℂ] H) (R : X →L[ℂ] Y) :
    J.adjoint.comp (P.comp L) - (J.adjoint.comp (P.comp J)).comp R =
      J.adjoint.comp (P.comp (L - J.comp R)) := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [sub_apply, comp_apply, map_sub]

private theorem left_residual_adjoint_factor (P : H →L[ℂ] H) (L : X →L[ℂ] H)
    (J : Y →L[ℂ] H) (R : X →L[ℂ] Y) :
    (L.adjoint.comp (P.comp J) - R.adjoint.comp (J.adjoint.comp (P.comp J))).adjoint =
      J.adjoint.comp (P.adjoint.comp (L - J.comp R)) := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [map_sub, adjoint_comp, adjoint_adjoint, comp_apply, sub_apply]

private theorem trial_factor (P : H →L[ℂ] H) (L : X →L[ℂ] H)
    (J : Y →L[ℂ] H) (R Q : X →L[ℂ] Y) :
    L.adjoint.comp (P.comp L) - (L.adjoint.comp (P.comp J)).comp R -
        Q.adjoint.comp (J.adjoint.comp (P.comp L)) +
        Q.adjoint.comp ((J.adjoint.comp (P.comp J)).comp R) =
      (L - J.comp Q).adjoint.comp (P.comp (L - J.comp R)) := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [map_sub, adjoint_comp, comp_apply, sub_apply, add_apply]
  abel

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace H] in
private theorem conjugated_synthesis_cancel (I : Y →L[ℂ] H) (J : Y ≃L[ℂ] Y)
    (R : X →L[ℂ] Y) :
    (I.comp J.toContinuousLinearMap).comp (J.symm.toContinuousLinearMap.comp R) = I.comp R := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]

private theorem euclidean_trial_row {I : Type*} [Fintype I] [DecidableEq I]
    (K : EuclideanSpace ℂ I →L[ℂ] H) (y : H) (n : I) :
    (K.adjoint y) n = inner ℂ (K (EuclideanSpace.single n (1 : ℂ))) y := by
  calc
    _ = inner ℂ (EuclideanSpace.single n (1 : ℂ)) (K.adjoint y) := by
      simp only [EuclideanSpace.inner_single_left, map_one, one_mul]
    _ = _ := adjoint_inner_right K _ _

end BlockAlgebra

private theorem subtype_comp_adjoint {X H : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [CompleteSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : Submodule ℂ H) [CompleteSpace U] (L : X →L[ℂ] U) :
    (U.subtypeL.comp L).adjoint = L.adjoint.comp U.orthogonalProjectionOnto := by
  rw [adjoint_comp, Submodule.adjoint_subtypeL]

/-- Synthesis of the physical low Fourier modes in the full graph. -/
def lowMassPhysicalMap (S : Finset Index) : EuclideanSpace ℂ S →L[ℂ] formGraph 0 :=
  (lowGraph 0 S).subtypeL.comp (lowMassChart S).toContinuousLinearMap

/-- Synthesis of normalized exterior coordinates in the full graph. -/
def weightedExteriorPhysicalMap (W : ComparableFourierWeight) (S : Finset Index) :
    exteriorGraph 0 S →L[ℂ] formGraph 0 :=
  (exteriorGraph 0 S).subtypeL.comp (W.exteriorChart S).toContinuousLinearMap

/-- Pull the physical trial columns back to the normalized exterior. -/
def weightedRightTrialOfRaw (W : ComparableFourierWeight) (S : Finset Index)
    (XRraw : EuclideanSpace ℂ S →L[ℂ] exteriorGraph 0 S) : EuclideanSpace ℂ S →L[ℂ] exteriorGraph 0 S :=
  (W.exteriorChart S).symm.toContinuousLinearMap.comp XRraw

/-- The left trial is the adjoint of the normalized trial for the
physical left-adjoint columns. -/
def weightedLeftTrialOfRaw (W : ComparableFourierWeight) (S : Finset Index)
    (XLaRaw : EuclideanSpace ℂ S →L[ℂ] exteriorGraph 0 S) : exteriorGraph 0 S →L[ℂ] EuclideanSpace ℂ S :=
  adjoint (𝕜 := ℂ) (E := EuclideanSpace ℂ S) (F := exteriorGraph 0 S) (weightedRightTrialOfRaw W S XLaRaw)

/-- The physical graph test or trial, obtained by subtracting the raw
exterior correction from the low synthesis. -/
def rawTrialDifference (S : Finset Index) (R : EuclideanSpace ℂ S →L[ℂ] exteriorGraph 0 S) :
    EuclideanSpace ℂ S →L[ℂ] formGraph 0 :=
  lowMassPhysicalMap S - (exteriorGraph 0 S).subtypeL.comp R

private theorem lowMassPhysicalMap_adjoint (S : Finset Index) :
    adjoint (𝕜 := ℂ) (E := EuclideanSpace ℂ S) (F := formGraph 0) (lowMassPhysicalMap S) =
      (adjoint (𝕜 := ℂ) (E := EuclideanSpace ℂ S) (F := lowGraph 0 S)
        (lowMassChart S).toContinuousLinearMap).comp (lowGraph 0 S).orthogonalProjectionOnto := by
  exact @subtype_comp_adjoint (EuclideanSpace ℂ S) (formGraph 0) _ _ _ _
    (Submodule.innerProductSpace (formGraph 0)) _ (lowGraph 0 S) _ (lowMassChart S).toContinuousLinearMap

theorem weightedExteriorPhysicalMap_adjoint (W : ComparableFourierWeight) (S : Finset Index) :
    adjoint (𝕜 := ℂ) (E := exteriorGraph 0 S) (F := formGraph 0) (weightedExteriorPhysicalMap W S) =
      (adjoint (𝕜 := ℂ) (E := exteriorGraph 0 S) (F := exteriorGraph 0 S)
        (W.exteriorChart S).toContinuousLinearMap).comp (exteriorGraph 0 S).orthogonalProjectionOnto := by
  exact @subtype_comp_adjoint (exteriorGraph 0 S) (formGraph 0) _
    (Submodule.innerProductSpace (exteriorGraph 0 S)) _ _ (Submodule.innerProductSpace (formGraph 0)) _
    (exteriorGraph 0 S) _ (W.exteriorChart S).toContinuousLinearMap

private theorem weightedExteriorPhysicalMap_comp_trial (W : ComparableFourierWeight) (S : Finset Index)
    (R : EuclideanSpace ℂ S →L[ℂ] exteriorGraph 0 S) :
    (weightedExteriorPhysicalMap W S).comp (weightedRightTrialOfRaw W S R) =
      (exteriorGraph 0 S).subtypeL.comp R := by
  let ni : InnerProductSpace ℂ (exteriorGraph 0 S) := Submodule.innerProductSpace _
  let ng : InnerProductSpace ℂ (formGraph 0) := Submodule.innerProductSpace _
  exact @conjugated_synthesis_cancel (EuclideanSpace ℂ S) (exteriorGraph 0 S) (formGraph 0)
    _ _ _ ni _ ng (exteriorGraph 0 S).subtypeL (W.exteriorChart S) R

variable (A : Field) (hA : BoundedField A) (E : ℝ) (z : Fin 3 → ℂ) (S : Finset Index)
  (W : ComparableFourierWeight)

private theorem massWeightedLowBlock_factor : massWeightedLowBlock A hA E z S =
    (adjoint (𝕜 := ℂ) (E := EuclideanSpace ℂ S) (F := formGraph 0) (lowMassPhysicalMap S)).comp
      ((complexFormPencil A hA E z).comp (lowMassPhysicalMap S)) := by
  simp only [lowMassPhysicalMap_adjoint]
  apply ContinuousLinearMap.ext
  intro v
  simp only [massWeightedLowBlock, lowBlock, lowMassPhysicalMap, comp_apply]

private theorem massWeightedUpperBlock_factor : massWeightedUpperBlock A hA E z S W =
    (adjoint (𝕜 := ℂ) (E := EuclideanSpace ℂ S) (F := formGraph 0) (lowMassPhysicalMap S)).comp
      ((complexFormPencil A hA E z).comp (weightedExteriorPhysicalMap W S)) := by
  simp only [lowMassPhysicalMap_adjoint]
  apply ContinuousLinearMap.ext
  intro v
  simp only [massWeightedUpperBlock, weightedUpperBlock, upperBlock,
    weightedExteriorPhysicalMap, comp_apply]

private theorem massWeightedLowerBlock_factor : massWeightedLowerBlock A hA E z S W =
    (adjoint (𝕜 := ℂ) (E := exteriorGraph 0 S) (F := formGraph 0) (weightedExteriorPhysicalMap W S)).comp
      ((complexFormPencil A hA E z).comp (lowMassPhysicalMap S)) := by
  simp only [weightedExteriorPhysicalMap_adjoint]
  apply ContinuousLinearMap.ext
  intro v
  simp only [massWeightedLowerBlock, weightedLowerBlock, lowerBlock,
    lowMassPhysicalMap, comp_apply]

private theorem weightedExteriorCompression_factor : weightedExteriorCompression W A hA E z S =
    (adjoint (𝕜 := ℂ) (E := exteriorGraph 0 S) (F := formGraph 0) (weightedExteriorPhysicalMap W S)).comp
      ((complexFormPencil A hA E z).comp (weightedExteriorPhysicalMap W S)) := by
  simp only [weightedExteriorPhysicalMap_adjoint]
  apply ContinuousLinearMap.ext
  intro v
  simp only [weightedExteriorCompression, complexExteriorCompression,
    weightedExteriorPhysicalMap, comp_apply]

/-- Right Schur residual of the normalized trial determined by raw columns. -/
def massWeightedRightResidualOfRaw (XRraw : EuclideanSpace ℂ S →L[ℂ] exteriorGraph 0 S) :
    EuclideanSpace ℂ S →L[ℂ] exteriorGraph 0 S :=
  massWeightedLowerBlock A hA E z S W -
    (weightedExteriorCompression W A hA E z S).comp (weightedRightTrialOfRaw W S XRraw)

/-- Left Schur residual of the normalized trial determined by raw
adjoint-left columns. -/
def massWeightedLeftResidualOfRaw (XLaRaw : EuclideanSpace ℂ S →L[ℂ] exteriorGraph 0 S) :
    exteriorGraph 0 S →L[ℂ] EuclideanSpace ℂ S :=
  massWeightedUpperBlock A hA E z S W -
    (weightedLeftTrialOfRaw W S XLaRaw).comp (weightedExteriorCompression W A hA E z S)

/-- The trial Schur operator for the two families of raw exterior columns. -/
def massWeightedTrialEffectiveOfRaw
    (XRraw XLaRaw : EuclideanSpace ℂ S →L[ℂ] exteriorGraph 0 S) : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S :=
  let XR := weightedRightTrialOfRaw W S XRraw
  let XL := weightedLeftTrialOfRaw W S XLaRaw
  massWeightedLowBlock A hA E z S - (massWeightedUpperBlock A hA E z S W).comp XR -
    XL.comp (massWeightedLowerBlock A hA E z S W) +
    XL.comp ((weightedExteriorCompression W A hA E z S).comp XR)

set_option maxHeartbeats 1000000 in
/-- The right weighted residual consists of applying the physical pencil
to the raw corrected low trial and testing on the weighted exterior. -/
theorem massWeightedRightResidualOfRaw_eq (XRraw : EuclideanSpace ℂ S →L[ℂ] exteriorGraph 0 S) :
    massWeightedRightResidualOfRaw A hA E z S W XRraw =
      (adjoint (𝕜 := ℂ) (E := exteriorGraph 0 S) (F := exteriorGraph 0 S)
        (W.exteriorChart S).toContinuousLinearMap).comp
      ((exteriorGraph 0 S).orthogonalProjectionOnto.comp
        ((complexFormPencil A hA E z).comp (rawTrialDifference S XRraw))) := by
  let P := complexFormPencil A hA E z
  let L := lowMassPhysicalMap S
  let R := weightedRightTrialOfRaw W S XRraw
  let ni : InnerProductSpace ℂ (exteriorGraph 0 S) := Submodule.innerProductSpace _
  let ng : InnerProductSpace ℂ (formGraph 0) := Submodule.innerProductSpace _
  have h₁ := congrArg₂ (fun (V : EuclideanSpace ℂ S →L[ℂ] exteriorGraph 0 S)
      (D : exteriorGraph 0 S →L[ℂ] exteriorGraph 0 S) => V - D.comp R)
    (massWeightedLowerBlock_factor A hA E z S W) (weightedExteriorCompression_factor A hA E z S W)
  have h₂ := @right_residual_factor (EuclideanSpace ℂ S) (exteriorGraph 0 S) (formGraph 0)
    _ _ _ ni _ _ ng _ P L (weightedExteriorPhysicalMap W S) R
  have h₃ := congrArg₂ (fun (J : formGraph 0 →L[ℂ] exteriorGraph 0 S)
      (T : EuclideanSpace ℂ S →L[ℂ] formGraph 0) => J.comp (P.comp (L - T)))
    (weightedExteriorPhysicalMap_adjoint W S) (weightedExteriorPhysicalMap_comp_trial W S XRraw)
  exact h₁.trans (h₂.trans h₃)

set_option maxHeartbeats 1000000 in
/-- The adjoint of the left weighted residual is obtained by the same
construction with the adjoint physical pencil. -/
theorem massWeightedLeftResidualOfRaw_adjoint_eq (XLaRaw : EuclideanSpace ℂ S →L[ℂ] exteriorGraph 0 S) :
    adjoint (𝕜 := ℂ) (E := exteriorGraph 0 S) (F := EuclideanSpace ℂ S)
      (massWeightedLeftResidualOfRaw A hA E z S W XLaRaw) =
      (adjoint (𝕜 := ℂ) (E := exteriorGraph 0 S) (F := exteriorGraph 0 S)
        (W.exteriorChart S).toContinuousLinearMap).comp
      ((exteriorGraph 0 S).orthogonalProjectionOnto.comp
        ((adjoint (𝕜 := ℂ) (E := formGraph 0) (F := formGraph 0) (complexFormPencil A hA E z)).comp
          (rawTrialDifference S XLaRaw))) := by
  let P := complexFormPencil A hA E z
  let L := lowMassPhysicalMap S
  let XL := weightedLeftTrialOfRaw W S XLaRaw
  let ni : InnerProductSpace ℂ (exteriorGraph 0 S) := Submodule.innerProductSpace _
  let ng : InnerProductSpace ℂ (formGraph 0) := Submodule.innerProductSpace _
  have h₁ := congrArg₂ (fun (U : exteriorGraph 0 S →L[ℂ] EuclideanSpace ℂ S)
      (D : exteriorGraph 0 S →L[ℂ] exteriorGraph 0 S) =>
      adjoint (𝕜 := ℂ) (E := exteriorGraph 0 S) (F := EuclideanSpace ℂ S) (U - XL.comp D))
    (massWeightedUpperBlock_factor A hA E z S W) (weightedExteriorCompression_factor A hA E z S W)
  have h₂ := @left_residual_adjoint_factor (EuclideanSpace ℂ S) (exteriorGraph 0 S) (formGraph 0)
    _ _ _ _ ni _ _ ng _ P L (weightedExteriorPhysicalMap W S) (weightedRightTrialOfRaw W S XLaRaw)
  have h₃ := congrArg₂ (fun (J : formGraph 0 →L[ℂ] exteriorGraph 0 S)
      (T : EuclideanSpace ℂ S →L[ℂ] formGraph 0) =>
      J.comp ((adjoint (𝕜 := ℂ) (E := formGraph 0) (F := formGraph 0) P).comp (L - T)))
    (weightedExteriorPhysicalMap_adjoint W S) (weightedExteriorPhysicalMap_comp_trial W S XLaRaw)
  exact h₁.trans (h₂.trans h₃)

set_option maxHeartbeats 1200000 in
/-- The trial Schur form is the physical pencil tested against the two raw
corrected graph functions. -/
theorem massWeightedTrialEffectiveOfRaw_eq (XRraw XLaRaw : EuclideanSpace ℂ S →L[ℂ] exteriorGraph 0 S) :
    massWeightedTrialEffectiveOfRaw A hA E z S W XRraw XLaRaw =
      (adjoint (𝕜 := ℂ) (E := EuclideanSpace ℂ S) (F := formGraph 0) (rawTrialDifference S XLaRaw)).comp
        ((complexFormPencil A hA E z).comp (rawTrialDifference S XRraw)) := by
  let P := complexFormPencil A hA E z
  let L := lowMassPhysicalMap S
  let R := weightedRightTrialOfRaw W S XRraw
  let XL := weightedLeftTrialOfRaw W S XLaRaw
  let ni : InnerProductSpace ℂ (exteriorGraph 0 S) := Submodule.innerProductSpace _
  let ng : InnerProductSpace ℂ (formGraph 0) := Submodule.innerProductSpace _
  have hLU := congrArg₂ (fun (Am : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S)
      (U : exteriorGraph 0 S →L[ℂ] EuclideanSpace ℂ S) => Am - U.comp R)
    (massWeightedLowBlock_factor A hA E z S) (massWeightedUpperBlock_factor A hA E z S W)
  have hLUV := congrArg₂ (fun (Am : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S)
      (V : EuclideanSpace ℂ S →L[ℂ] exteriorGraph 0 S) => Am - XL.comp V)
    hLU (massWeightedLowerBlock_factor A hA E z S W)
  have hD := congrArg (fun (D : exteriorGraph 0 S →L[ℂ] exteriorGraph 0 S) => XL.comp (D.comp R))
    (weightedExteriorCompression_factor A hA E z S W)
  have h₁ := congrArg₂ (· + ·) hLUV hD
  have h₂ := @trial_factor (EuclideanSpace ℂ S) (exteriorGraph 0 S) (formGraph 0)
    _ _ _ _ ni _ _ ng _ P L (weightedExteriorPhysicalMap W S) R (weightedRightTrialOfRaw W S XLaRaw)
  have h₃ := congrArg₂ (fun (U V : EuclideanSpace ℂ S →L[ℂ] formGraph 0) =>
      (adjoint (𝕜 := ℂ) (E := EuclideanSpace ℂ S) (F := formGraph 0) (L - U)).comp (P.comp (L - V)))
    (weightedExteriorPhysicalMap_comp_trial W S XLaRaw) (weightedExteriorPhysicalMap_comp_trial W S XRraw)
  exact h₁.trans (h₂.trans h₃)

/-- A trial Schur row is the physical weak pairing against its corrected
low Fourier plane wave. -/
theorem massWeightedTrialEffectiveOfRaw_coord (XRraw XLaRaw : EuclideanSpace ℂ S →L[ℂ] exteriorGraph 0 S)
    (v : EuclideanSpace ℂ S) (n : S) :
    massWeightedTrialEffectiveOfRaw A hA E z S W XRraw XLaRaw v n =
      inner ℂ (fourierGraphMode n.1 - (XLaRaw (EuclideanSpace.single n (1 : ℂ))).1)
        (complexFormPencil A hA E z ((lowMassChart S v).1 - (XRraw v).1)) := by
  rw [massWeightedTrialEffectiveOfRaw_eq, comp_apply]
  let ng : InnerProductSpace ℂ (formGraph 0) := Submodule.innerProductSpace _
  rw [@euclidean_trial_row (formGraph 0) _ ng _ S _ _ (rawTrialDifference S XLaRaw)]
  simp only [rawTrialDifference, lowMassPhysicalMap, sub_apply, comp_apply, Submodule.subtypeL_apply,
    ContinuousLinearEquiv.coe_coe, lowMassChart_single]

section FiniteSynthesis

private def exteriorFourierMode (S : Finset Index) (n : Index) (hn : n ∉ S) : exteriorGraph 0 S :=
  ⟨fourierGraphMode n, fourierGraphMode_mem_exteriorGraph S n hn⟩

private def finiteExteriorSynthesis (F S : Finset Index) (hFS : Disjoint F S) :
    (F → ℂ) →ₗ[ℂ] exteriorGraph 0 S where
  toFun c := ∑ n : F, c n • exteriorFourierMode S n.1 (fun hn => (Finset.disjoint_left.mp hFS) n.2 hn)
  map_add' c d := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a c := by simp only [Pi.smul_apply, smul_smul, Finset.smul_sum, RingHom.id_apply, smul_eq_mul]

/-- Synthesize an exterior trial from a finite coefficient matrix. The
rows of the matrix are exterior Fourier labels and the columns are low
mass coordinates. -/
def rawExteriorTrialFromMatrix (F S : Finset Index) (hFS : Disjoint F S)
    (M : Matrix F S ℂ) : EuclideanSpace ℂ S →L[ℂ] exteriorGraph 0 S :=
  ((finiteExteriorSynthesis F S hFS).comp
    (M.mulVecLin.comp (WithLp.linearEquiv 2 ℂ (S → ℂ)).toLinearMap)).toContinuousLinearMap

/-- Exact physical Fourier coefficients of a finite trial, including the
zero extension outside its row set. -/
theorem rawExteriorTrialFromMatrix_coeff (F S : Finset Index) (hFS : Disjoint F S)
    (M : Matrix F S ℂ) (v : EuclideanSpace ℂ S) (n : Index) :
    mFourierCoeff (formGraphValue 0 (rawExteriorTrialFromMatrix F S hFS M v).1) n =
      if hn : n ∈ F then M.mulVec v.ofLp ⟨n, hn⟩ else 0 := by
  classical
  let K := ((coefficientCLM n).comp (formGraphValue 0)).comp (exteriorGraph 0 S).subtypeL
  have hK (u : exteriorGraph 0 S) : K u = mFourierCoeff (formGraphValue 0 u.1) n :=
    coefficientCLM_apply _ _
  rw [← hK]
  change K (∑ j : F, (M.mulVec v.ofLp j) •
    exteriorFourierMode S j.1 (fun hj => (Finset.disjoint_left.mp hFS) j.2 hj)) = _
  rw [map_sum]
  have hterm (j : F) : K ((M.mulVec v.ofLp j) •
      exteriorFourierMode S j.1 (fun hj => (Finset.disjoint_left.mp hFS) j.2 hj)) =
      (M.mulVec v.ofLp j) * (if n = j.1 then 1 else 0) := by
    rw [map_smul, hK]
    change (M.mulVec v.ofLp j) • mFourierCoeff (formGraphValue 0 (fourierGraphMode j.1)) n = _
    rw [fourierGraphMode_coeff, smul_eq_mul]
  simp only [hterm]
  by_cases hn : n ∈ F
  · have he (j : F) : (M.mulVec v.ofLp j) * (if n = j.1 then 1 else 0) =
        if (⟨n, hn⟩ : F) = j then M.mulVec v.ofLp j else 0 := by
      simp [Subtype.ext_iff]
    simp only [he, Finset.sum_ite_eq, Finset.mem_univ, ite_true, dite_eq_left hn]
  · rw [dite_eq_right hn]
    apply Finset.sum_eq_zero
    intro j _
    have hj : n ≠ j.1 := fun he => hn (he.symm ▸ j.2)
    simp [hj]

theorem rawExteriorTrialFromMatrix_supported (F S : Finset Index) (hFS : Disjoint F S)
    (M : Matrix F S ℂ) (v : EuclideanSpace ℂ S) :
    FourierGraphSupported F (rawExteriorTrialFromMatrix F S hFS M v).1 := by
  intro n hn
  rw [rawExteriorTrialFromMatrix_coeff, dite_eq_right hn]

end FiniteSynthesis

end PeriodicAcoustic.ComplexResidual
