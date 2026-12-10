import PeriodicAcoustic.Class59FiniteSignedIntegrals
import PeriodicAcoustic.Class59FiniteAxialSignedLower
import PeriodicAcoustic.Class59PhysicalTailIntegral
import PeriodicAcoustic.Class59RetainedSquareRows

/-! The exact Class 59 retained physical form and exterior tail are lower
bounds for the original signed weak form on every finite reflected panel. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class59

open Class37

attribute [local instance] circleHaarMeasureSpace

theorem finiteReflectedSignedLower (e : ℝ) (β : TransversePhase) (S : Finset ℤ)
    (hS : ∀ n ∈ S, 1 ≤ n) (hRet : retainedPositiveLabels ⊆ S) (u : formGraph 0)
    (hu : AxialL2SupportedOn (finiteReflectedAxialRows S : Set ℤ) (formGraphValue 0 u)) :
    retainedPhysicalPairing (formGraphValue 0 u) +
      (∑ n ∈ finiteReflectedAxialRows S, if n < -4 ∨ 4 ≤ n then
        axialTailTerm (formGraphValue 0 u) n else 0) ≤ dividedSignedForm e β u := by
  let f := formGraphValue 0 u
  let J := finiteReflectedAxialRows S
  have hCore : ({1,2,3} : Finset ℤ) ⊆ S := hRet
  let signed (y : Class43.TransverseCell) :=
    ∑ r ∈ J, ∑ m ∈ J, conj (rowAmplitude f y r)*fullSignedAxialEntry y r m*rowAmplitude f y m
  let tail (y : Class43.TransverseCell) :=
    ∑ n ∈ J, if n < -4 ∨ 4 ≤ n then (1/25 : ℝ) * |axialMomentumReal n| *
      ‖transverseSectorForcing n f y‖^2 else 0
  have hQ : Integrable (retainedPhysicalIntegrand f) volume := retainedPhysicalIntegrand_integrable f
  have hSigned : Integrable signed volume := physicalSignedIntegrand_integrable f J
  have hTail : Integrable tail volume := axialExteriorPhysicalTail_integrable J 4 f
  have hPoint (y : Class43.TransverseCell) :
      (retainedPhysicalIntegrand f y).re+tail y ≤ (signed y).re := by
    exact finiteReflectedSigned_ge_retained_and_tail S hS hRet y (rowAmplitude f y)
      (fun a r s hr => retainedSquareRow_apply_eq_outerSquare_on_positiveLabels a r hr s y S hS hCore _)
  have hI : (∫ y : Class43.TransverseCell, RCLike.re (retainedPhysicalIntegrand f y)+tail y) ≤
      ∫ y : Class43.TransverseCell, RCLike.re (signed y) :=
    integral_mono_ae (hQ.re.add hTail) hSigned.re
      (Eventually.of_forall fun y => by simpa only [RCLike.re_eq_complex_re] using hPoint y)
  have hTailEq : (∫ y : Class43.TransverseCell, tail y) =
      ∑ n ∈ J, if n < -4 ∨ 4 ≤ n then axialTailTerm f n else 0 :=
    integral_axialExteriorPhysicalTail J 4 f
  rw [integral_add hQ.re hTail,integral_re hQ,integral_re hSigned,hTailEq] at hI
  rw [retainedPhysicalPairing_eq_integral,dividedSignedForm_eq_integral_finiteAxial e β J u hu]
  simpa only [RCLike.re_eq_complex_re] using hI

end PeriodicAcoustic.Class59
