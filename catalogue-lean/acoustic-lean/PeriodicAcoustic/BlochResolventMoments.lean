import PeriodicAcoustic.ResolventScalarMeasure
import PeriodicAcoustic.WholeSpaceDirectIntegral

/-! The scalar spectral moments of the Euclidean reference resolvent are the
Bloch averages of the scalar moments of its compact fibre resolvents. -/

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace PeriodicAcoustic
attribute [local instance] circleHaarMeasureSpace

variable (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)

/-- Pointwise fibre formula for every integer power, with one exceptional
null set allowed for the chosen vector and integer. -/
theorem wholeSpaceResolvent_pow_bloch_ae (n : ℕ) (f : WholeSpaceL2) :
    ∀ᵐ q : Cell ∂volume, periodicWholeSpaceBlochEquiv (((wholeSpaceResolvent A hA a ha hell)^n) f) q =
      ((fibreResolvent A hA a ha hell (blochPhaseLift q))^n) (periodicWholeSpaceBlochEquiv f q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let v := ((wholeSpaceResolvent A hA a ha hell)^n) f
    have he := wholeSpaceResolvent_bloch A hA a ha hell v
    filter_upwards [ih,referenceResolventSection_ae A hA a ha hell (periodicWholeSpaceBlochEquiv v)] with q hi hq
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp]
    change periodicWholeSpaceBlochEquiv (wholeSpaceResolvent A hA a ha hell v) q = _
    rw [he, hq]
    exact congrArg (fibreResolvent A hA a ha hell (blochPhaseLift q)) hi

variable (hs : ∀ x i j, A x i j = A x j i)

def wholeResolventVectorMeasure (f : WholeSpaceL2) : Measure ℝ :=
  scalarSpectralMeasure (wholeSpaceResolvent A hA a ha hell)
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (wholeSpaceResolvent_symmetric A hA hs a ha hell)) f

def fibreResolventVectorMeasure (f : WholeSpaceL2) (q : Cell) : Measure ℝ :=
  scalarSpectralMeasure (fibreResolvent A hA a ha hell (blochPhaseLift q))
    (fibreResolvent_isSelfAdjoint A hA hs a ha hell _) (periodicWholeSpaceBlochEquiv f q)

private theorem fibre_pow_moment_ae (n : ℕ) (f : WholeSpaceL2) :
    (fun q : Cell => ∫ z, z^n ∂fibreResolventVectorMeasure A hA a ha hell hs f q) =ᵐ[volume]
      fun q => (inner ℂ (periodicWholeSpaceBlochEquiv f q)
        (periodicWholeSpaceBlochEquiv (((wholeSpaceResolvent A hA a ha hell)^n) f) q)).re := by
  filter_upwards [wholeSpaceResolvent_pow_bloch_ae A hA a ha hell n f] with q hq
  rw [fibreResolventVectorMeasure,integral_pow_scalarSpectralMeasure,hq]

theorem integrable_fibre_pow_moment (n : ℕ) (f : WholeSpaceL2) :
    Integrable (fun q : Cell => ∫ z, z^n ∂fibreResolventVectorMeasure A hA a ha hell hs f q) volume := by
  apply Integrable.congr _ (fibre_pow_moment_ae A hA a ha hell hs n f).symm
  exact (L2.integrable_inner (𝕜 := ℂ) _ _).re

theorem wholeSpace_scalarSpectralMeasure_integral_pow (n : ℕ) (f : WholeSpaceL2) :
    ∫ z, z^n ∂wholeResolventVectorMeasure A hA a ha hell hs f =
      ∫ q : Cell, (∫ z, z^n ∂fibreResolventVectorMeasure A hA a ha hell hs f q) := by
  rw [wholeResolventVectorMeasure,integral_pow_scalarSpectralMeasure,
    ← periodicWholeSpaceBlochEquiv.inner_map_map,L2.inner_def,
    ← integral_congr_ae (fibre_pow_moment_ae A hA a ha hell hs n f).symm]
  exact (integral_re (L2.integrable_inner (𝕜 := ℂ) _ _)).symm

private theorem integral_polynomial_expand (P : Polynomial ℝ)
    (T : Type*) [NormedAddCommGroup T] [InnerProductSpace ℂ T] [CompleteSpace T]
    (R : T →L[ℂ] T) (hR : IsSelfAdjoint R) (v : T) :
    ∫ z, P.eval z ∂scalarSpectralMeasure R hR v =
      ∑ n ∈ P.support, P.coeff n * (∫ z, z^n ∂scalarSpectralMeasure R hR v) := by
  have he (z : ℝ) : P.eval z = ∑ n ∈ P.support, P.coeff n * z^n := Polynomial.eval_eq_sum
  simp_rw [he]
  rw [integral_finsetSum _ (fun n _ => (integrable_scalarSpectralMeasure R hR v (·^n)
    (continuous_id.pow n)).const_mul _)]
  simp only [integral_const_mul]

theorem integrable_fibre_polynomial_moment (P : Polynomial ℝ) (f : WholeSpaceL2) :
    Integrable (fun q : Cell => ∫ z, P.eval z ∂fibreResolventVectorMeasure A hA a ha hell hs f q) volume := by
  simp_rw [fibreResolventVectorMeasure,integral_polynomial_expand]
  exact integrable_finsetSum _ fun n _ => (integrable_fibre_pow_moment A hA a ha hell hs n f).const_mul _

/-- Polynomial moment transfer for the actual Euclidean and compact physical
fibre scalar spectral measures. -/
theorem wholeSpace_scalarSpectralMeasure_integral_polynomial (P : Polynomial ℝ) (f : WholeSpaceL2) :
    ∫ z, P.eval z ∂wholeResolventVectorMeasure A hA a ha hell hs f =
      ∫ q : Cell, (∫ z, P.eval z ∂fibreResolventVectorMeasure A hA a ha hell hs f q) := by
  rw [wholeResolventVectorMeasure,integral_polynomial_expand]
  simp_rw [fibreResolventVectorMeasure,integral_polynomial_expand]
  change ∑ n ∈ P.support, P.coeff n * (∫ z, z^n ∂wholeResolventVectorMeasure A hA a ha hell hs f) =
    ∫ q : Cell, ∑ n ∈ P.support, P.coeff n * (∫ z, z^n ∂fibreResolventVectorMeasure A hA a ha hell hs f q)
  rw [integral_finsetSum P.support (fun n _ => (integrable_fibre_pow_moment A hA a ha hell hs n f).const_mul (P.coeff n))]
  apply Finset.sum_congr rfl
  intro n _
  rw [integral_const_mul]
  exact congrArg (P.coeff n * ·) (wholeSpace_scalarSpectralMeasure_integral_pow A hA a ha hell hs n f)

end PeriodicAcoustic
