import PeriodicAcoustic.Class62SharpenedCertificate

/-! Interpretation of the sharpened Class 62 coefficient and row computations. -/

open UnitAddTorus
open scoped ComplexConjugate

namespace PeriodicAcoustic.Class62

open Class59

/-- The exact rational list has the actual signed coefficients of the Class 49 tensor. -/
theorem sharpenedAxialCoefficient_toComplex (a : AxialHop) :
    GaussianRat.toComplex (sharpenedAxialCoefficient a) =
      Class49.tensor.coefficient (axialHopLabel a) 0 0 := by
  cases a with
  | none =>
    have h0 : (0 : Index) ∉ Class49.frequencies := by decide +kernel
    have hs : (∑ g ∈ Class49.frequencies, ((if g = 0 then Class49.amplitude g else 0) +
        if g = 0 then conj (Class49.amplitude g) else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro g hg
      have hn : g ≠ 0 := fun he => h0 (he ▸ hg)
      simp [hn]
    simp only [axialHopLabel, TrigTensor.coefficient, Class49.tensor, ite_true, and_self,
      neg_eq_zero]
    rw [hs]
    apply Complex.ext <;> norm_num [GaussianRat.toComplex_eq, sharpenedAxialCoefficient]
  | some a =>
    obtain ⟨j,s⟩ := a
    have hz : GaussianRat.toComplex (sharpenedAxialCoefficient (some (j,false))) =
        Class49.weight j := by
      fin_cases j <;> apply Complex.ext <;>
        norm_num [GaussianRat.toComplex_eq, sharpenedAxialCoefficient, Class49.weight]
    cases s
    · rw [axialHopLabel, ite_eq_right Bool.false_ne_true, Class49.coefficient_stored]
      exact hz
    · rw [axialHopLabel, ite_eq_left rfl, TrigTensor.coefficient_neg, Class49.coefficient_stored]
      change GaussianRat.toComplex (star (sharpenedAxialCoefficient (some (j,false)))) =
        conj (Class49.weight j)
      rw [GaussianRat.toComplex_star, hz]

theorem sharpenedAxialMomentum_toComplex (n : ℤ) :
    GaussianRat.toComplex (sharpenedAxialMomentum n) =
      ((n : ℂ)+1/2)+((7/10 : ℝ) : ℂ)*Complex.I := by
  apply Complex.ext <;> norm_num [GaussianRat.toComplex_eq, sharpenedAxialMomentum,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.div_re,
    Complex.div_im]

/-- The integer test computes the least upward-rounded modulus on the required grid. -/
theorem sharpenedRoundedModulus_le_iff (z : GaussianRat) (k : ℕ) :
    sharpenedRoundedModulus z ≤ k ↔ ‖GaussianRat.toComplex z‖ ≤ (k : ℝ)/100000000 := by
  let q : ℚ := z.re^2+z.im^2
  have hq : (q : ℝ) = ‖GaussianRat.toComplex z‖^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, GaussianRat.toComplex_eq]
    simp only [q, Rat.cast_add, Rat.cast_pow]
    ring
  have hqn : 0 ≤ q.num := by
    by_contra! hn
    have hn' : (q.num : ℝ) < 0 := by exact_mod_cast hn
    have hd : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
    have hneg : (q : ℝ) < 0 := by
      rw [Rat.cast_def]
      exact div_neg_of_neg_of_pos hn' hd
    rw [hq] at hneg
    exact (not_lt_of_ge (sq_nonneg _)) hneg
  have hscaled : ((10^16*q.num.toNat : ℕ) : ℝ)/(q.den : ℝ) =
      (10^16 : ℝ)*‖GaussianRat.toComplex z‖^2 := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← Int.cast_natCast,
      Int.toNat_of_nonneg hqn, mul_div_assoc, ← Rat.cast_def, hq]
  change ceilSqrt (roundUpQuotient (10^16*q.num.toNat) q.den) ≤ k ↔ _
  rw [ceilSqrt_le_iff]
  have hc : roundUpQuotient (10^16*q.num.toNat) q.den ≤ k^2 ↔
      (roundUpQuotient (10^16*q.num.toNat) q.den : ℤ) ≤ ((k^2 : ℕ) : ℤ) := by
    exact_mod_cast Iff.rfl
  rw [hc, roundUpQuotient_eq_intCeil _ _ q.den_pos, Int.ceil_le, hscaled]
  push_cast
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
  rw [div_pow]
  constructor <;> intro h <;> nlinarith only [h]

theorem sharpenedRoundedModulus_dominates (z : GaussianRat) :
    ‖GaussianRat.toComplex z‖ ≤ (sharpenedRoundedModulus z : ℝ)/100000000 :=
  (sharpenedRoundedModulus_le_iff z _).mp le_rfl

/-- Each horizontal Laurent coefficient is rounded only after exact addition,
and the resulting row bound holds at every horizontal phase. -/
theorem sharpenedRoundedModulus_laurent_bound {ι : Type*} (hs : Finset ι)
    (c : ι → GaussianRat) (phase : ι → ℂ) (hphase : ∀ h ∈ hs, ‖phase h‖ = 1) :
    ‖∑ h ∈ hs, GaussianRat.toComplex (c h) * phase h‖ ≤
      ∑ h ∈ hs, (sharpenedRoundedModulus (c h) : ℝ)/100000000 := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro h hh
  rw [norm_mul, hphase h hh, mul_one]
  exact sharpenedRoundedModulus_dominates (c h)

theorem sharpenedWitness_entry_lower {R Rfree : DetuningSparseRows} {x : Array ℕ}
    (hc : checkSharpenedWitness R Rfree x = true) {i : ℕ} (hi : i < x.size) :
    1685957 ≤ x[i] := by
  simp only [checkSharpenedWitness, checkSharpenedWeights, Bool.and_eq_true] at hc
  exact of_decide_eq_true ((Array.all_eq_true.mp hc.1.1.2) i hi)

theorem sharpenedRatios_row_bound {R : DetuningSparseRows} {x : Array ℕ}
    {is : List ℕ} {ppm : ℕ} (hc : checkSharpenedRatios R x is ppm = true)
    {i : ℕ} (hi : i ∈ is) :
    (rowResponse R x i : ℝ)/10000000000000000 ≤
      ((ppm : ℝ)/1000000) * ((signedWeightMilli (sharpenedGrid.row i).1 : ℝ)/1000) *
        ((x.getD i 0 : ℝ)/100000000) := by
  have hN : 10*rowResponse R x i ≤ ppm*signedWeightMilli (sharpenedGrid.row i).1*x.getD i 0 :=
    of_decide_eq_true ((List.all_eq_true.mp hc) i hi)
  have h : (10 : ℝ)*rowResponse R x i ≤
      (ppm : ℝ)*(signedWeightMilli (sharpenedGrid.row i).1 : ℝ)*x.getD i 0 := by exact_mod_cast hN
  nlinarith only [h]

theorem sharpenedWitness_interior_bound {R Rfree : DetuningSparseRows} {x : Array ℕ}
    (hc : checkSharpenedWitness R Rfree x = true)
    {i : ℕ} (hi : i < sharpenedGrid.size) (hr : (sharpenedGrid.row i).2.natAbs ≤ 29) :
    (rowResponse R x i : ℝ)/10000000000000000 ≤
      ((989344 : ℝ)/1000000) * ((signedWeightMilli (sharpenedGrid.row i).1 : ℝ)/1000) *
        ((x.getD i 0 : ℝ)/100000000) := by
  simp only [checkSharpenedWitness, Bool.and_eq_true] at hc
  apply sharpenedRatios_row_bound hc.1.2
  simp [sharpenedInteriorIndices, hi, hr]

theorem sharpenedWitness_far_bound {R Rfree : DetuningSparseRows} {x : Array ℕ}
    (hc : checkSharpenedWitness R Rfree x = true)
    {i : ℕ} (hi : i < sharpenedGrid.size) (hr : (sharpenedGrid.row i).2.natAbs = 29) :
    (rowResponse Rfree x i : ℝ)/10000000000000000 ≤
      ((754953 : ℝ)/1000000) * ((signedWeightMilli (sharpenedGrid.row i).1 : ℝ)/1000) *
        ((x.getD i 0 : ℝ)/100000000) := by
  simp only [checkSharpenedWitness, Bool.and_eq_true] at hc
  apply sharpenedRatios_row_bound hc.2
  simp [sharpenedFarIndices, hi, hr]

end PeriodicAcoustic.Class62
