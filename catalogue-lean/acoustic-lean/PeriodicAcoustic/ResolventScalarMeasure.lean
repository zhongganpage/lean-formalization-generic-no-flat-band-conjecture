import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! Scalar spectral measures for a bounded self-adjoint operator, obtained
from the continuous functional calculus and the real Riesz representation theorem. -/

noncomputable section
open MeasureTheory Set
open scoped CompactlySupported InnerProductSpace ENNReal
namespace PeriodicAcoustic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def spectralTestFunctional (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (v : H) :
    C_c(spectrum ℝ T,ℝ) →ₚ[ℝ] ℝ := by
  let L := Complex.reCLM.comp (((innerSL ℂ v).comp (ContinuousLinearMap.apply ℂ H v)).restrictScalars ℝ)
  let f : C_c(spectrum ℝ T,ℝ) →ₗ[ℝ] C(spectrum ℝ T,ℝ) :=
    { toFun := fun g => g.toContinuousMap, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact PositiveLinearMap.mk₀ (L.toLinearMap.comp ((cfcHom (R := ℝ) hT).toLinearMap.comp f))
    (fun g hg => (ContinuousLinearMap.nonneg_iff_isPositive.mp ((cfcHom_nonneg_iff hT).mpr
      (show 0 ≤ g.toContinuousMap from hg))).re_inner_nonneg_right v)

/-- The scalar spectral measure, viewed as a finite Borel measure on ℝ. -/
def scalarSpectralMeasure (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (v : H) : Measure ℝ :=
  (RealRMK.rieszMeasure (spectralTestFunctional T hT v)).map Subtype.val

instance (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (v : H) :
    IsFiniteMeasure (scalarSpectralMeasure T hT v) := by
  unfold scalarSpectralMeasure
  infer_instance

theorem scalarSpectralMeasure_ae_spectrum (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (v : H) :
    ∀ᵐ r ∂scalarSpectralMeasure T hT v, r ∈ spectrum ℝ T := by
  apply ae_map_iff (measurable_subtype_coe.aemeasurable) (spectrum.isClosed T).measurableSet |>.mpr
  exact Filter.Eventually.of_forall Subtype.property

/-- Integration of every continuous real test is the corresponding diagonal
matrix element in the continuous functional calculus. -/
theorem integral_scalarSpectralMeasure (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (v : H)
    (f : ℝ → ℝ) (hf : Continuous f) :
    ∫ x, f x ∂scalarSpectralMeasure T hT v = (inner ℂ v (cfc f T v)).re := by
  rw [scalarSpectralMeasure,integral_map measurable_subtype_coe.aemeasurable hf.aestronglyMeasurable,
    cfc_apply f T hT hf.continuousOn]
  let g : C_c(spectrum ℝ T,ℝ) := CompactlySupportedContinuousMap.continuousMapEquiv
    (⟨fun x => f x, hf.comp continuous_subtype_val⟩ : C(spectrum ℝ T,ℝ))
  exact RealRMK.integral_rieszMeasure (spectralTestFunctional T hT v) g

theorem integrable_scalarSpectralMeasure (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (v : H)
    (f : ℝ → ℝ) (hf : Continuous f) : Integrable f (scalarSpectralMeasure T hT v) := by
  rw [scalarSpectralMeasure, integrable_map_measure hf.aestronglyMeasurable measurable_subtype_coe.aemeasurable]
  exact (hf.comp continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integral_pow_scalarSpectralMeasure (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (v : H) (n : ℕ) :
    ∫ x, x^n ∂scalarSpectralMeasure T hT v = (inner ℂ v ((T^n) v)).re := by
  rw [integral_scalarSpectralMeasure T hT v (fun x => x^n) (continuous_id.pow n)]
  congr 3
  rw [cfc_apply (fun x : ℝ => x^n) T hT (show Continuous (fun x : ℝ => x^n) from continuous_id.pow n).continuousOn]
  exact (map_pow (cfcHom (R := ℝ) hT) ((ContinuousMap.id ℝ).restrict (spectrum ℝ T)) n).trans
    (congrArg (· ^ n) (cfcHom_id (R := ℝ) hT))

theorem scalarSpectralMeasure_univ_real (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (v : H) :
    (scalarSpectralMeasure T hT v).real univ = ‖v‖^2 := by
  simpa only [pow_zero,one_apply_eq_self,integral_const,smul_eq_mul,mul_one] using
    (integral_pow_scalarSpectralMeasure T hT v 0).trans ((norm_sq_eq_re_inner (𝕜 := ℂ) v).symm)

end PeriodicAcoustic
