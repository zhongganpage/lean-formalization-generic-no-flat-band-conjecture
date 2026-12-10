import PeriodicAcoustic.Class37AxialSliceFourier
import PeriodicAcoustic.Class37OuterAxialWeights
import PeriodicAcoustic.Class37OuterPolynomialPhase

/-! Finite polynomial values and axial momentum on the unit circle, with
the exact positive-frequency lower bound in normalized Haar measure. -/

noncomputable section

open Filter MeasureTheory Polynomial UnitAddTorus
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class37

attribute [local instance] circleHaarMeasureSpace
local instance circlePolynomialProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem fourier_zpow_one (j : ℤ) (t : UnitAddCircle) : (fourier 1 t)^j = fourier j t := by
  rw [fourier_one,fourier_apply,AddCircle.toCircle_zsmul,Circle.coe_zpow]

theorem fourier_pow_one (j : ℕ) (t : UnitAddCircle) : (fourier 1 t)^j = fourier (j : ℤ) t := by
  rw [← zpow_natCast,fourier_zpow_one]

theorem exists_fourier_one_eq {z : ℂ} (hz : ‖z‖ = 1) : ∃ t : UnitAddCircle, fourier 1 t = z := by
  let w : Circle := ⟨z,mem_sphere_zero_iff_norm.mpr hz⟩
  obtain ⟨t,ht⟩ := (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 by norm_num)).surjective w
  exact ⟨t,by rw [fourier_one,← AddCircle.homeomorphCircle_apply (show (1 : ℝ) ≠ 0 by norm_num),ht]⟩

def circlePolynomialValue (p : ℂ[X]) (t : UnitAddCircle) : ℂ := p.eval (fourier 1 t)

def circlePolynomialMomentum (p : ℂ[X]) (t : UnitAddCircle) : ℂ :=
  ((2*Real.pi : ℝ) : ℂ) * (fourier 1 t) * p.derivative.eval (fourier 1 t)

theorem circlePolynomialValue_continuous (p : ℂ[X]) : Continuous (circlePolynomialValue p) :=
  p.continuous.comp (fourier 1).continuous

theorem circlePolynomialMomentum_continuous (p : ℂ[X]) : Continuous (circlePolynomialMomentum p) :=
  (continuous_const.mul (fourier 1).continuous).mul (p.derivative.continuous.comp (fourier 1).continuous)

theorem circlePolynomialValue_mul (p q : ℂ[X]) (t : UnitAddCircle) :
    circlePolynomialValue (p*q) t = circlePolynomialValue p t*circlePolynomialValue q t := by
  simp only [circlePolynomialValue,eval_mul]

theorem circlePolynomialMomentum_mul (p q : ℂ[X]) (t : UnitAddCircle) :
    circlePolynomialMomentum (p*q) t = circlePolynomialMomentum p t*circlePolynomialValue q t+
      circlePolynomialValue p t*circlePolynomialMomentum q t := by
  simp only [circlePolynomialValue,circlePolynomialMomentum,derivative_mul,eval_add,eval_mul]
  ring

theorem circlePolynomialValue_monomial (k : ℕ) (a : ℂ) (t : UnitAddCircle) :
    circlePolynomialValue (monomial k a) t = a*fourier (k : ℤ) t := by
  rw [circlePolynomialValue,eval_monomial,fourier_pow_one]

theorem circlePolynomialMomentum_monomial (k : ℕ) (a : ℂ) (t : UnitAddCircle) :
    circlePolynomialMomentum (monomial k a) t = (axialLabelMomentum (k : ℤ) : ℂ)*(a*fourier (k : ℤ) t) := by
  cases k with
  | zero => simp [circlePolynomialMomentum,axialLabelMomentum]
  | succ k =>
    simp only [circlePolynomialMomentum,derivative_monomial_succ,eval_monomial,axialLabelMomentum]
    rw [← fourier_pow_one (k+1),pow_succ]
    push_cast
    ring

theorem circlePolynomialValue_finsetSum {ι : Type*} (S : Finset ι) (P : ι → ℂ[X]) (t : UnitAddCircle) :
    circlePolynomialValue (∑ i ∈ S, P i) t = ∑ i ∈ S, circlePolynomialValue (P i) t := by
  simp only [circlePolynomialValue,eval_finsetSum]

theorem circlePolynomialMomentum_finsetSum {ι : Type*} (S : Finset ι) (P : ι → ℂ[X]) (t : UnitAddCircle) :
    circlePolynomialMomentum (∑ i ∈ S, P i) t = ∑ i ∈ S, circlePolynomialMomentum (P i) t := by
  simp only [circlePolynomialMomentum,map_sum,eval_finsetSum,Finset.mul_sum]

private theorem integral_fourier_pair (j k : ℤ) :
    (∫ t : UnitAddCircle, conj (fourier j t)*fourier k t) = if j = k then 1 else 0 := by
  simp_rw [← fourier_neg (n := j)]
  change fourierCoeff (fourier k) j = _
  rw [fourierCoeff_fourier]
  by_cases h : j = k <;> simp [h]

private theorem integral_finite_circle_pair (S : Finset ℕ) (a b : ℕ → ℂ) :
    (∫ t : UnitAddCircle, conj (∑ n ∈ S, a n*fourier (n : ℤ) t)*(∑ m ∈ S, b m*fourier (m : ℤ) t)) =
      ∑ n ∈ S, conj (a n)*b n := by
  have hpoint (t : UnitAddCircle) : conj (∑ n ∈ S, a n*fourier (n : ℤ) t)*(∑ m ∈ S, b m*fourier (m : ℤ) t) =
      ∑ n ∈ S, ∑ m ∈ S, (conj (a n)*b m)*(conj (fourier (n : ℤ) t)*fourier (m : ℤ) t) := by
    simp only [map_sum,map_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    ring
  let H (n m : ℕ) (t : UnitAddCircle) := (conj (a n)*b m)*(conj (fourier (n : ℤ) t)*fourier (m : ℤ) t)
  have hH (n m : ℕ) : Integrable (H n m) :=
    (continuous_const.mul ((Complex.continuous_conj.comp (fourier (n : ℤ)).continuous).mul
      (fourier (m : ℤ)).continuous)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [hpoint]
  change (∫ t, ∑ n ∈ S, ∑ m ∈ S, H n m t) = _
  rw [integral_finsetSum _ (fun n _ => integrable_finsetSum _ (fun m _ => hH n m))]
  apply Finset.sum_congr rfl
  intro n hn
  rw [integral_finsetSum _ (fun m _ => hH n m)]
  simp only [H,integral_const_mul,integral_fourier_pair,Int.natCast_inj]
  rw [Finset.sum_eq_single_of_mem n hn]
  · simp
  · intro m _ hm
    simp [Ne.symm hm]

/-- The axial momentum form of a polynomial is diagonal, with the
physical weights `2πn`. -/
theorem circlePolynomial_energy_sum (p : ℂ[X]) :
    (∫ t, (conj (circlePolynomialValue p t)*circlePolynomialMomentum p t).re) =
      ∑ n ∈ p.support, axialLabelMomentum (n : ℤ)*‖p.coeff n‖^2 := by
  have hV (t : UnitAddCircle) : circlePolynomialValue p t = ∑ n ∈ p.support, p.coeff n*fourier (n : ℤ) t := by
    conv_lhs => rw [p.as_sum_support]
    simp only [circlePolynomialValue_finsetSum,circlePolynomialValue_monomial]
  have hD (t : UnitAddCircle) : circlePolynomialMomentum p t =
      ∑ n ∈ p.support, ((axialLabelMomentum (n : ℤ) : ℂ)*p.coeff n)*fourier (n : ℤ) t := by
    conv_lhs => rw [p.as_sum_support]
    simp only [circlePolynomialMomentum_finsetSum,circlePolynomialMomentum_monomial,mul_assoc]
  let f : UnitAddCircle → ℂ := fun t => conj (circlePolynomialValue p t)*circlePolynomialMomentum p t
  have hf : Integrable f := ((Complex.continuous_conj.comp (circlePolynomialValue_continuous p)).mul
    (circlePolynomialMomentum_continuous p)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hre : (∫ t, (f t).re) = (∫ t, f t).re := by
    simpa only [RCLike.re_eq_complex_re] using integral_re hf
  change (∫ t, (f t).re) = _
  rw [hre]
  dsimp only [f]
  simp_rw [hV,hD]
  rw [integral_finite_circle_pair,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [mul_left_comm,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem circlePolynomial_mass_sum (p : ℂ[X]) :
    (∫ t, ‖circlePolynomialValue p t‖^2) = ∑ n ∈ p.support, ‖p.coeff n‖^2 := by
  have hV (t : UnitAddCircle) : circlePolynomialValue p t = ∑ n ∈ p.support, p.coeff n*fourier (n : ℤ) t := by
    conv_lhs => rw [p.as_sum_support]
    simp only [circlePolynomialValue_finsetSum,circlePolynomialValue_monomial]
  let f : UnitAddCircle → ℂ := fun t => conj (circlePolynomialValue p t)*circlePolynomialValue p t
  have hf : Integrable f := ((Complex.continuous_conj.comp (circlePolynomialValue_continuous p)).mul
    (circlePolynomialValue_continuous p)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (t : UnitAddCircle) : ‖circlePolynomialValue p t‖^2 = (f t).re := by
    dsimp only [f]
    rw [← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  simp_rw [he]
  have hre : (∫ t, (f t).re) = (∫ t, f t).re := by
    simpa only [RCLike.re_eq_complex_re] using integral_re hf
  rw [hre]
  dsimp only [f]
  simp_rw [hV]
  rw [integral_finite_circle_pair,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem circlePolynomialMomentum_lower_positive (p : ℂ[X]) (N : ℕ) (hP : ∀ n ≤ N, p.coeff n = 0) :
    2*Real.pi*((N : ℝ)+1)*(∫ t, ‖circlePolynomialValue p t‖^2) ≤
      ∫ t, (conj (circlePolynomialValue p t)*circlePolynomialMomentum p t).re := by
  rw [circlePolynomial_mass_sum,circlePolynomial_energy_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  have hne := mem_support_iff.mp hn
  have h : N+1 ≤ n := by by_contra! h; exact hne (hP n (by omega))
  have h' : (N : ℝ)+1 ≤ (n : ℝ) := by exact_mod_cast h
  unfold axialLabelMomentum
  push_cast
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h' (by positivity)) (sq_nonneg _)

theorem circlePolynomial_mul_coeff_lower_zero (p q : ℂ[X]) (N : ℕ) (hq : ∀ n ≤ N, q.coeff n = 0) :
    ∀ n ≤ N, (p*q).coeff n = 0 := by
  intro n hn
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro i hi
  have hij := Finset.mem_antidiagonal.mp hi
  rw [hq i.2 (by omega),mul_zero]

end PeriodicAcoustic.Class37
