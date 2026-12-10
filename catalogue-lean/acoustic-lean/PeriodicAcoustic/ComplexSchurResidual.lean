import PeriodicAcoustic.ComplexPhysicalPersistence
import PeriodicAcoustic.TwoSidedSchurResidual

/-! Applying the two-sided Schur residual certificate to the complex Bloch
form pencil on its fixed graph. -/

noncomputable section

open UnitAddTorus

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

namespace ComplexResidual

private abbrev lowGraphNormedSpace (S : Finset Index) : NormedSpace ℂ (lowGraph 0 S) :=
  (Submodule.innerProductSpace (lowGraph 0 S)).toNormedSpace

private abbrev exteriorGraphNormedSpace (S : Finset Index) : NormedSpace ℂ (exteriorGraph 0 S) :=
  (Submodule.innerProductSpace (exteriorGraph 0 S)).toNormedSpace

variable (A : Field) (hA : BoundedField A) (E : ℝ) (z : Fin 3 → ℂ) (S : Finset Index)

/-- The low-to-low block. -/
def lowBlock : lowGraph 0 S →L[ℂ] lowGraph 0 S :=
  (lowGraph 0 S).orthogonalProjectionOnto.comp
    ((complexFormPencil A hA E z).comp (lowGraph 0 S).subtypeL)

/-- The exterior-to-low block. -/
def upperBlock : exteriorGraph 0 S →L[ℂ] lowGraph 0 S :=
  (lowGraph 0 S).orthogonalProjectionOnto.comp
    ((complexFormPencil A hA E z).comp (exteriorGraph 0 S).subtypeL)

/-- The low-to-exterior block. -/
def lowerBlock : lowGraph 0 S →L[ℂ] exteriorGraph 0 S :=
  (exteriorGraph 0 S).orthogonalProjectionOnto.comp
    ((complexFormPencil A hA E z).comp (lowGraph 0 S).subtypeL)

/-- The Schur residual inequalities in the fixed graph norms. A chosen
bound can be shared by the exterior inverses of an energy interval. -/
def Passes (D : exteriorGraph 0 S ≃L[ℂ] exteriorGraph 0 S)
    (XR : lowGraph 0 S →L[ℂ] exteriorGraph 0 S) (XL : exteriorGraph 0 S →L[ℂ] lowGraph 0 S)
    (m : ℝ) (inverseBound : ℝ := ‖D.symm.toContinuousLinearMap‖) : Prop :=
  (∀ v, m * ‖v‖ ≤ ‖@Schur.trialEffective _ _ _ (lowGraphNormedSpace S) _
    (exteriorGraphNormedSpace S) (lowBlock A hA E z S) (upperBlock A hA E z S)
    (lowerBlock A hA E z S) D XR XL v‖) ∧
  ‖@Schur.leftResidual _ _ _ (lowGraphNormedSpace S) _ (exteriorGraphNormedSpace S)
      (upperBlock A hA E z S) D XL‖ * inverseBound *
    ‖@Schur.rightResidual _ _ _ (lowGraphNormedSpace S) _ (exteriorGraphNormedSpace S)
      (lowerBlock A hA E z S) D XR‖ < m

set_option maxHeartbeats 1600000 in
/-- A certified trial Schur margin excludes the complex fibre at this phase. -/
theorem not_complexPresent_of_residual (D : exteriorGraph 0 S ≃L[ℂ] exteriorGraph 0 S)
    (hD : D.toContinuousLinearMap = complexExteriorCompression A hA E z S)
    (XR : lowGraph 0 S →L[ℂ] exteriorGraph 0 S) (XL : exteriorGraph 0 S →L[ℂ] lowGraph 0 S)
    {m : ℝ} (hpasses : Passes A hA E z S D XR XL m) :
    ¬ ComplexPresent A hA E z := by
  let L := formGraphSplit 0 S
  have hsplit (v : lowGraph 0 S × exteriorGraph 0 S) :
      L.symm (complexFormPencil A hA E z (L v)) =
        (lowBlock A hA E z S v.1 + upperBlock A hA E z S v.2,
          lowerBlock A hA E z S v.1 + D v.2) := by
    have hDv : D v.2 = complexExteriorCompression A hA E z S v.2 :=
      DFunLike.congr_fun hD v.2
    rw [hDv]
    apply Prod.ext <;>
      simp only [L, lowBlock, upperBlock, lowerBlock, complexExteriorCompression,
        formGraphSplit_symm_fst, formGraphSplit_symm_snd, formGraphSplit_apply,
        ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, map_add, Prod.fst_add, Prod.snd_add]
  rintro ⟨u, hu, huz⟩
  apply @Schur.no_nonzero_block_solution_of_residual _ _ _ (lowGraphNormedSpace S) _
    (exteriorGraphNormedSpace S) (lowBlock A hA E z S) (upperBlock A hA E z S)
    (lowerBlock A hA E z S) D XR XL m hpasses.1 hpasses.2
  refine ⟨L.symm u, fun hz => hu (L.symm.map_eq_zero_iff.mp hz), ?_⟩
  rw [← hsplit, L.apply_symm_apply, huz, map_zero]

set_option maxHeartbeats 1000000 in
/-- A certificate at one complex phase suffices to exclude a real flat energy. -/
theorem not_flat_of_residual (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (D : exteriorGraph 0 S ≃L[ℂ] exteriorGraph 0 S)
    (hD : D.toContinuousLinearMap = complexExteriorCompression A hA E z S)
    (XR : lowGraph 0 S →L[ℂ] exteriorGraph 0 S) (XL : exteriorGraph 0 S →L[ℂ] lowGraph 0 S)
    {m : ℝ} (hpasses : Passes A hA E z S D XR XL m) :
    ¬ Flat A E := by
  intro hflat
  exact not_complexPresent_of_residual A hA E z S D hD XR XL hpasses
    ((flat_iff_complex_persistence A hA a ha hell E).mp hflat z)

end ComplexResidual

end PeriodicAcoustic
