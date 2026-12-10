import PeriodicAcoustic.FourierGap
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-! Exact moments of the normalized three-dimensional Brillouin cube.
The coefficients of an integrated phase polynomial are weighted by
rationals computed from the exponents of its monomials. -/

open Set MeasureTheory
open scoped BigOperators Interval

namespace PeriodicAcoustic.PhasePolynomialMoment

/-- Integrate a power on one normalized coordinate interval. -/
def moment1 (n : ℕ) : ℚ :=
  ((1/2 : ℚ)^(n+1) - (-1/2 : ℚ)^(n+1)) / ((n : ℚ)+1)

/-- The rational integral of the monomial with the three given powers. -/
def powersMoment (ν : Fin 3 → ℕ) : ℚ := ∏ i, moment1 (ν i)

/-- The moment indexed by the exponent type used by multivariate polynomials. -/
def moment (ν : Fin 3 →₀ ℕ) : ℚ := powersMoment ν

theorem integral_coordinate_power (n : ℕ) :
    (∫ x in Icc (-1/2 : ℝ) (1/2), x^n) = (moment1 n : ℝ) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1/2 : ℝ) ≤ 1/2),
    integral_pow]
  simp only [moment1, Rat.cast_div, Rat.cast_sub, Rat.cast_pow, Rat.cast_neg, Rat.cast_one,
    Rat.cast_ofNat, Rat.cast_add, Rat.cast_natCast]

theorem closedBall_eq_coordinate_intervals :
    Metric.closedBall (0 : Phase) (1/2) = Set.univ.pi (fun _ : Fin 3 => Icc (-1/2 : ℝ) (1/2)) := by
  rw [closedBall_pi _ (by norm_num : (0 : ℝ) ≤ 1/2)]
  simp [Real.closedBall_eq_Icc, div_eq_mul_inv]

theorem integral_powerProduct (ν : Fin 3 → ℕ) :
    (∫ κ in Metric.closedBall (0 : Phase) (1/2), ∏ i, κ i ^ ν i) = (powersMoment ν : ℝ) := by
  rw [closedBall_eq_coordinate_intervals, volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun i (x : ℝ) => x ^ ν i)]
  simp_rw [integral_coordinate_power]
  exact (Rat.cast_prod _ _).symm

theorem integral_monomial (ν : Fin 3 →₀ ℕ) :
    (∫ κ in Metric.closedBall (0 : Phase) (1/2), ∏ i, κ i ^ ν i) = (moment ν : ℝ) :=
  integral_powerProduct ν

theorem integral_powerProduct_ofReal {𝕜 : Type*} [RCLike 𝕜] (ν : Fin 3 → ℕ) :
    (∫ κ in Metric.closedBall (0 : Phase) (1/2), ∏ i, (κ i : 𝕜) ^ ν i) = ((powersMoment ν : ℝ) : 𝕜) := by
  simp_rw [← RCLike.ofReal_pow, ← RCLike.ofReal_prod, integral_ofReal, integral_powerProduct]

theorem integral_monomial_ofReal {𝕜 : Type*} [RCLike 𝕜] (ν : Fin 3 →₀ ℕ) :
    (∫ κ in Metric.closedBall (0 : Phase) (1/2), ∏ i, (κ i : 𝕜) ^ ν i) = ((moment ν : ℝ) : 𝕜) :=
  integral_powerProduct_ofReal ν

/-- Integrating a finite polynomial in real phase coordinates gives the
finite coefficient sum with the exact rational moment of every monomial. -/
theorem integral_eval₂ {R 𝕜 : Type*} [CommSemiring R] [RCLike 𝕜]
    (φ : R →+* 𝕜) (P : MvPolynomial (Fin 3) R) :
    (∫ κ in Metric.closedBall (0 : Phase) (1/2), P.eval₂ φ (fun i => (κ i : 𝕜))) =
      ∑ ν ∈ P.support, φ (P.coeff ν) * ((moment ν : ℝ) : 𝕜) := by
  have h (ν : Fin 3 →₀ ℕ) : Continuous (fun κ : Phase => φ (P.coeff ν) * ∏ i, (κ i : 𝕜)^ν i) :=
    continuous_const.mul (continuous_finsetProd _ fun i _ => (RCLike.continuous_ofReal.comp (continuous_apply i)).pow _)
  simp_rw [MvPolynomial.eval₂_eq']
  rw [integral_finsetSum P.support (fun ν _ => (h ν).continuousOn.integrableOn_compact (isCompact_closedBall _ _))]
  simp_rw [integral_const_mul, integral_monomial_ofReal]

/-- Compute the same finite sum in the coefficient algebra before applying
the chosen embedding into the real or complex numbers. -/
def weightedCoefficientSum {R : Type*} [CommSemiring R] [Algebra ℚ R] (P : MvPolynomial (Fin 3) R) : R :=
  ∑ ν ∈ P.support, P.coeff ν * algebraMap ℚ R (moment ν)

private theorem map_rat_algebraMap_ofReal {R 𝕜 : Type*} [CommSemiring R] [Algebra ℚ R] [RCLike 𝕜]
    (φ : R →+* 𝕜) (r : ℚ) : φ (algebraMap ℚ R r) = ((r : ℝ) : 𝕜) := by
  rw [RCLike.ofReal_ratCast]
  exact map_ratCast (φ.comp (algebraMap ℚ R)) r

theorem integral_eval₂_eq_map_weightedCoefficientSum {R 𝕜 : Type*} [CommSemiring R] [Algebra ℚ R] [RCLike 𝕜]
    (φ : R →+* 𝕜) (P : MvPolynomial (Fin 3) R) :
    (∫ κ in Metric.closedBall (0 : Phase) (1/2), P.eval₂ φ (fun i => (κ i : 𝕜))) =
      φ (weightedCoefficientSum P) := by
  rw [integral_eval₂, weightedCoefficientSum, map_sum]
  simp

/-- A list of terms gives a directly executable representation of a
polynomial integral, including when some powers occur more than once. -/
def weightedTerms {R : Type*} [CommSemiring R] [Algebra ℚ R]
    (terms : List ((Fin 3 → ℕ) × R)) : R :=
  (terms.map fun t => t.2 * algebraMap ℚ R (powersMoment t.1)).sum

/-- Pointwise evaluation of the same list before integration. -/
def evalTerms {R T : Type*} [CommSemiring R] [CommSemiring T] (φ : R →+* T)
    (terms : List ((Fin 3 → ℕ) × R)) (κ : Fin 3 → T) : T :=
  (terms.map fun t => φ t.2 * ∏ i, κ i ^ t.1 i).sum

theorem integral_evalTerms_eq_map_weightedTerms {R 𝕜 : Type*} [CommSemiring R] [Algebra ℚ R] [RCLike 𝕜]
    (φ : R →+* 𝕜) (terms : List ((Fin 3 → ℕ) × R)) :
    (∫ κ in Metric.closedBall (0 : Phase) (1/2), evalTerms φ terms (fun i => (κ i : 𝕜))) =
      φ (weightedTerms terms) := by
  have hterm (t : (Fin 3 → ℕ) × R) : Continuous (fun κ : Phase => φ t.2 * ∏ i, (κ i : 𝕜)^t.1 i) :=
    continuous_const.mul (continuous_finsetProd _ fun i _ => (RCLike.continuous_ofReal.comp (continuous_apply i)).pow _)
  have hc (ts : List ((Fin 3 → ℕ) × R)) : Continuous (fun κ : Phase => evalTerms φ ts (fun i => (κ i : 𝕜))) := by
    induction ts with
    | nil => exact continuous_const
    | cons t ts ih => exact (hterm t).add ih
  induction terms with
  | nil => simp [evalTerms, weightedTerms]
  | cons t ts ih =>
    let K := Metric.closedBall (0 : Phase) (1/2)
    have hK : IsCompact K := isCompact_closedBall _ _
    change (∫ κ in K, φ t.2 * (∏ i, (κ i : 𝕜)^t.1 i) + evalTerms φ ts (fun i => (κ i : 𝕜))) =
      φ (t.2 * algebraMap ℚ R (powersMoment t.1) + weightedTerms ts)
    rw [integral_add ((hterm t).continuousOn.integrableOn_compact hK) ((hc ts).continuousOn.integrableOn_compact hK),
      integral_const_mul, integral_powerProduct_ofReal, ih, map_add, map_mul, map_rat_algebraMap_ofReal]

end PeriodicAcoustic.PhasePolynomialMoment
