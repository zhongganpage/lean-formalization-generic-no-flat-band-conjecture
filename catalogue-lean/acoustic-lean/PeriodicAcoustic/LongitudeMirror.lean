import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Real.Irrational

/-! Exact Fourier obstruction to a common longitude mirror for separate centers. -/

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace PeriodicAcoustic

private local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def longitudePhase (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

private theorem longitudePhase_add (x y : ℝ) :
    longitudePhase (x + y) = longitudePhase x * longitudePhase y := by
  unfold longitudePhase
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem longitudePhase_eq_one_iff (x : ℝ) : longitudePhase x = 1 ↔ ∃ n : ℤ, x = n := by
  rw [longitudePhase, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    have h := congrArg Complex.im hn
    have h' : 2 * Real.pi * x = 2 * Real.pi * (n : ℝ) := by
      simpa [Complex.mul_im, Complex.mul_re, mul_assoc, mul_left_comm, mul_comm] using h
    exact ⟨n, mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) h'⟩
  · rintro ⟨n, rfl⟩
    use n
    push_cast
    ring

def longitudePolynomial {α : Type*} (S : Finset α) (label : α → ℤ) (weight : α → ℂ)
    (z : AddCircle (1 : ℝ)) : ℂ := ∑ i ∈ S, weight i * fourier (label i) z

private theorem longitudePolynomial_coeff {α : Type*} (S : Finset α) (label : α → ℤ)
    (weight : α → ℂ) (k : ℤ) : fourierCoeff (longitudePolynomial S label weight) k =
      ∑ i ∈ S, if label i = k then weight i else 0 := by
  unfold longitudePolynomial
  rw [show (fun z => ∑ i ∈ S, weight i * fourier (label i) z) =
    (∑ i ∈ S, fun z : AddCircle (1 : ℝ) => weight i * fourier (label i) z) from by
      funext z
      simp only [Finset.sum_apply]]
  rw [fourierCoeff.sum]
  · simp only [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [fourierCoeff.const_mul, fourierCoeff_fourier]
    by_cases h : label i = k
    · simp [h]
    · simp [h, Ne.symm h]
  · intro i _
    exact ((fourier (T := 1) (label i)).continuous.const_mul (weight i)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

private theorem longitudePolynomial_reflect {α : Type*} (S : Finset α) (label : α → ℤ)
    (weight : α → ℂ) (z₀ : ℝ) (z : AddCircle (1 : ℝ)) :
    longitudePolynomial S label weight (↑(2 * z₀) - z) =
      longitudePolynomial S (fun i => -label i)
        (fun i => weight i * longitudePhase (2 * (label i : ℝ) * z₀)) z := by
  induction z using QuotientAddGroup.induction_on with
  | _ z =>
    change longitudePolynomial S label weight (↑(2 * z₀) - (z : AddCircle (1 : ℝ))) = _
    rw [← QuotientAddGroup.mk_sub]
    unfold longitudePolynomial
    apply Finset.sum_congr rfl
    intro i _
    simp only [fourier_coe_apply, longitudePhase, Complex.ofReal_one, div_one]
    rw [mul_assoc (weight i), ← Complex.exp_add]
    push_cast
    congr 2
    ring

private theorem longitudePolynomial_reflection_coeff {α : Type*} (S : Finset α) (label : α → ℤ)
    (weight : α → ℂ) (z₀ : ℝ)
    (h : ∀ z : AddCircle (1 : ℝ),
      longitudePolynomial S label weight (↑(2 * z₀) - z) = longitudePolynomial S label weight z)
    (k : ℤ) :
    (∑ i ∈ S, if label i = k then weight i else 0) =
      (∑ i ∈ S, if label i = -k then weight i else 0) * longitudePhase (-2 * (k : ℝ) * z₀) := by
  have h' : longitudePolynomial S label weight = longitudePolynomial S (fun i => -label i)
      (fun i => weight i * longitudePhase (2 * (label i : ℝ) * z₀)) := by
    funext z
    exact (h z).symm.trans (longitudePolynomial_reflect S label weight z₀ z)
  have hcoeff := congrArg (fun f => fourierCoeff f k) h'
  simp only [longitudePolynomial_coeff] at hcoeff
  rw [hcoeff, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : label i = -k
  · simp [hi]
  · have hj : -label i ≠ k := by simpa [neg_eq_iff_eq_neg] using hi
    simp [hi, hj]

/-- The retained native first medium harmonics have no alias from an active label. -/
theorem mirror_first_harmonic_no_alias {Q N L j n : ℤ} (hQ : 0 < Q)
    (hN : Q * (L + 1) < N) (hj : |j| ≤ L) {e : ℤ} (he : e = 1 ∨ e = -1)
    (hf : Q * j + N * n = Q * e) : j = e ∧ n = 0 := by
  have hL : 0 ≤ L := (abs_nonneg _).trans hj
  have hNp : 0 < N := (mul_pos hQ (by omega : 0 < L + 1)).trans hN
  have hbound : |e - j| ≤ L + 1 := calc
    _ ≤ |e| + |j| := abs_sub _ _
    _ ≤ L + 1 := by rcases he with rfl | rfl <;> norm_num <;> omega
  have hprod : N * n = Q * (e - j) := by linarith [mul_sub Q e j]
  have habs := congrArg abs hprod
  rw [abs_mul, abs_of_pos hNp, abs_mul, abs_of_pos hQ] at habs
  by_contra! hbad
  have hn : n ≠ 0 := by
    intro hn
    have hj' : j = e := mul_left_cancel₀ hQ.ne' (by simpa [hn] using hf)
    exact hbad hj' hn
  have hnone : 1 ≤ |n| := by have hp := abs_pos.mpr hn; omega
  have hlower := mul_le_mul_of_nonneg_left hnone hNp.le
  have hupper := mul_le_mul_of_nonneg_left hbound hQ.le
  linarith

/-- The real first coefficient centered at `w₀` cannot share a physical mirror
with the nonzero centered active cosine. The finite spectrum is explicit. -/
theorem no_common_longitude_mirror
    {Q N L : ℤ} (hQ : 0 < Q) (hN : Q * (L + 1) < N) (hL : 1 ≤ L)
    {w₀ : ℝ} (hw₀ : Irrational w₀) {a b : ℝ} (hb : b ≠ 0)
    (S : Finset (ℤ × ℤ)) (hS : ∀ p ∈ S, |p.1| ≤ L)
    (hpos : ((1 : ℤ), (0 : ℤ)) ∈ S) (hneg : ((-1 : ℤ), (0 : ℤ)) ∈ S)
    (r : ℤ × ℤ → ℝ) (hr : r (1, 0) = r (-1, 0)) (hr₀ : r (1, 0) ≠ 0) :
    let active := longitudePolynomial ({-1, 0, 1} : Finset ℤ) (fun n => N * n)
      (fun n => if n = 0 then (a : ℂ) else (b : ℂ))
    let mixed := longitudePolynomial S (fun p => Q * p.1 + N * p.2)
      (fun p => (r p : ℂ) * longitudePhase (-(p.1 : ℝ) * w₀))
    ¬ ∃ z₀ : ℝ, (∀ z : AddCircle (1 : ℝ), active (↑(2 * z₀) - z) = active z) ∧
      (∀ z : AddCircle (1 : ℝ), mixed (↑(2 * z₀) - z) = mixed z) := by
  dsimp only
  rintro ⟨z₀, ha, hm⟩
  have hNp : 0 < N := (mul_pos hQ (by omega : 0 < L + 1)).trans hN
  have hA := longitudePolynomial_reflection_coeff _ _ _ _ ha N
  have hNneg : N ≠ -N := by omega
  have hActive : longitudePhase (-2 * (N : ℝ) * z₀) = 1 := by
    simp [hNp.ne', hNneg] at hA
    exact (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hb) (by simpa using hA.symm))
  obtain ⟨u, hu⟩ := (longitudePhase_eq_one_iff _).mp hActive
  have hM := longitudePolynomial_reflection_coeff _ _ _ _ hm Q
  have hsingle (e : ℤ) (he : e = 1 ∨ e = -1) (heS : (e, 0) ∈ S) :
      (∑ p ∈ S, if Q * p.1 + N * p.2 = Q * e then
        (r p : ℂ) * longitudePhase (-(p.1 : ℝ) * w₀) else 0) =
        (r (e, 0) : ℂ) * longitudePhase (-(e : ℝ) * w₀) := by
    rw [Finset.sum_eq_single_of_mem (e, 0) heS]
    · simp
    · intro p hp hpe
      have hne : Q * p.1 + N * p.2 ≠ Q * e := by
        intro hf
        obtain ⟨h₁, h₂⟩ := mirror_first_harmonic_no_alias hQ hN (hS p hp) he hf
        exact hpe (Prod.ext h₁ h₂)
      simp [hne]
  have hp := hsingle 1 (Or.inl rfl) hpos
  have hn := hsingle (-1) (Or.inr rfl) hneg
  simp only [mul_one, mul_neg, Int.cast_one, Int.cast_neg, neg_neg, one_mul, neg_one_mul] at hp hn
  rw [hp, hn, ← hr, mul_assoc] at hM
  have hM' := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr₀) hM
  rw [← longitudePhase_add] at hM'
  have hphase := calc
    longitudePhase (2 * w₀ - 2 * (Q : ℝ) * z₀) =
        longitudePhase (w₀ + -w₀) := by
      rw [show 2 * w₀ - 2 * (Q : ℝ) * z₀ = w₀ + (w₀ + -2 * (Q : ℝ) * z₀) by ring]
      rw [longitudePhase_add, ← hM', ← longitudePhase_add]
    _ = 1 := by simp [longitudePhase]
  obtain ⟨v, hv⟩ := (longitudePhase_eq_one_iff _).mp hphase
  apply hw₀.ne_rational (N * v - Q * u) (2 * N)
  push_cast
  apply (eq_div_iff (by positivity : 2 * (N : ℝ) ≠ 0)).mpr
  nlinarith [congrArg (fun x : ℝ => (N : ℝ) * x) hv, congrArg (fun x : ℝ => (Q : ℝ) * x) hu]

/-- For every positive stretch below one, the real centered first Fourier
integral of the inverse square is strictly negative. -/
theorem inverse_square_centered_first_negative (c : ℝ) (hc : 0 < c) (hc₁ : c < 1) :
    (∫ θ in -Real.pi..Real.pi, Real.cos θ / (1 + c * Real.cos θ) ^ 2) < 0 := by
  let g := fun θ : ℝ => Real.cos θ / (1 + c * Real.cos θ) ^ 2
  have hden (θ : ℝ) : 0 < 1 + c * Real.cos θ := by
    have h := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos θ) hc.le
    linarith
  have hg : Continuous g := Real.continuous_cos.div
    ((continuous_const.add (continuous_const.mul Real.continuous_cos)).pow 2)
    (fun θ => (pow_pos (hden θ) _).ne')
  have hdiff (θ : ℝ) : Real.cos θ - g θ =
      c * (Real.cos θ) ^ 2 * (2 + c * Real.cos θ) / (1 + c * Real.cos θ) ^ 2 := by
    dsimp [g]
    have hsq := (pow_pos (hden θ) 2).ne'
    apply (eq_div_iff hsq).mpr
    rw [sub_mul, div_mul_cancel₀ _ hsq]
    ring
  have hle (θ : ℝ) : g θ ≤ Real.cos θ := by
    apply sub_nonneg.mp
    rw [hdiff]
    have h₂ : 0 ≤ 2 + c * Real.cos θ := by linarith [hden θ]
    positivity
  have hlt : g 0 < Real.cos 0 := by
    apply sub_pos.mp
    rw [hdiff]
    simp only [Real.cos_zero, one_pow, mul_one]
    positivity
  have hπ : -Real.pi < Real.pi := by linarith [Real.pi_pos]
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hπ
    hg.continuousOn Real.continuous_cos.continuousOn (fun θ _ => hle θ)
    ⟨0, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, hlt⟩
  rw [integral_cos, Real.sin_neg, Real.sin_pi, neg_zero, sub_zero] at h
  exact h

/-- The centered imaginary first integral vanishes by the odd sine. -/
theorem inverse_square_centered_first_sine (c : ℝ) :
    (∫ θ in -Real.pi..Real.pi, Real.sin θ / (1 + c * Real.cos θ) ^ 2) = 0 := by
  let f := fun θ : ℝ => Real.sin θ / (1 + c * Real.cos θ) ^ 2
  have h := intervalIntegral.integral_comp_neg (f := f) (a := -Real.pi) (b := Real.pi)
  simp only [neg_neg] at h
  have hodd (θ : ℝ) : f (-θ) = -f θ := by simp [f, Real.sin_neg, Real.cos_neg, neg_div]
  simp only [hodd, intervalIntegral.integral_neg] at h
  change (∫ θ in -Real.pi..Real.pi, f θ) = 0
  linarith

/-- A positive ordinary stretch cannot cancel the real first coefficient
after averaging over the ordinary torus. -/
theorem averaged_inverse_square_centered_first_negative
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (hμ : μ ≠ 0)
    (c : Ω → ℝ) (h₀ : ∀ x, 0 < c x) (h₁ : ∀ x, c x < 1)
    (hI : Integrable
      (fun x => ∫ θ in -Real.pi..Real.pi, Real.cos θ / (1 + c x * Real.cos θ) ^ 2) μ) :
    (∫ x, (∫ θ in -Real.pi..Real.pi, Real.cos θ / (1 + c x * Real.cos θ) ^ 2) ∂μ) < 0 := by
  let F := fun x => -(∫ θ in -Real.pi..Real.pi, Real.cos θ / (1 + c x * Real.cos θ) ^ 2)
  have hF (x : Ω) : 0 < F x := neg_pos.mpr (inverse_square_centered_first_negative (c x) (h₀ x) (h₁ x))
  have hpos := (integral_pos_iff_support_of_nonneg (fun x => (hF x).le) hI.neg).mpr (by
    rw [show Function.support F = Set.univ from Set.eq_univ_of_forall fun x => (hF x).ne']
    exact pos_iff_ne_zero.mpr (Measure.measure_univ_ne_zero.mpr hμ))
  dsimp only [F] at hpos
  rw [integral_neg] at hpos
  exact neg_pos.mp hpos

private local instance : Fact (0 < (2 * Real.pi)) := ⟨by positivity⟩

/-- The actual inverse squared cosine stretch on the native angle circle. -/
def centeredInverseSquareStretch (c : ℝ) (z : AddCircle (2 * Real.pi)) : ℂ :=
  (1 / (1 + c * (fourier 1 z).re) ^ 2 : ℝ)

private theorem centeredInverseSquareStretch_coe (c θ : ℝ) :
    centeredInverseSquareStretch c (θ : AddCircle (2 * Real.pi)) =
      (1 / (1 + c * Real.cos θ) ^ 2 : ℝ) := by
  unfold centeredInverseSquareStretch
  have hangle : 2 * (Real.pi : ℂ) * Complex.I * (1 : ℤ) * (θ : ℂ) /
      ((2 * Real.pi : ℝ) : ℂ) = (θ : ℂ) * Complex.I := by
    push_cast
    field_simp [Real.pi_ne_zero]
  rw [fourier_coe_apply, hangle, Complex.exp_mul_I]
  simp

/-- Both actual first native Fourier coefficients have the same strictly
negative real value, with no assumption of smallness beyond positivity. -/
theorem centered_inverse_square_fourier_first (c : ℝ) (hc : 0 < c) (hc₁ : c < 1)
    (e : ℤ) (he : e = 1 ∨ e = -1) :
    fourierCoeff (centeredInverseSquareStretch c) e =
      ((1 / (2 * Real.pi)) *
        (∫ θ in -Real.pi..Real.pi, Real.cos θ / (1 + c * Real.cos θ) ^ 2) : ℝ) := by
  have he' : (e : ℂ) = 1 ∨ (e : ℂ) = -1 := by rcases he with rfl | rfl <;> norm_num
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hperiod : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have hden (θ : ℝ) : (1 + c * Real.cos θ) ^ 2 ≠ 0 := by
    have h := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos θ) hc.le
    exact (pow_pos (by linarith : 0 < 1 + c * Real.cos θ) 2).ne'
  let g := fun θ : ℝ => Real.cos θ / (1 + c * Real.cos θ) ^ 2
  let k := fun θ : ℝ => Real.sin θ / (1 + c * Real.cos θ) ^ 2
  have hg : Continuous g := Real.continuous_cos.div
    ((continuous_const.add (continuous_const.mul Real.continuous_cos)).pow 2) hden
  have hk : Continuous k := Real.continuous_sin.div
    ((continuous_const.add (continuous_const.mul Real.continuous_cos)).pow 2) hden
  have hfun (θ : ℝ) : (fourier (-e) (θ : AddCircle (2 * Real.pi))) •
      centeredInverseSquareStretch c (θ : AddCircle (2 * Real.pi)) =
      (g θ : ℂ) + (- (e : ℂ) * Complex.I) * (k θ : ℂ) := by
    rw [smul_eq_mul, centeredInverseSquareStretch_coe, fourier_coe_apply]
    have hangle : 2 * (Real.pi : ℂ) * Complex.I * ((-e : ℤ) : ℂ) * (θ : ℂ) /
        ((2 * Real.pi : ℝ) : ℂ) = ((-e : ℤ) : ℂ) * (θ : ℂ) * Complex.I := by
      push_cast
      field_simp [hπ]
    rw [hangle]
    have hpair : Complex.cos ((- (e : ℂ)) * (θ : ℂ)) = (Real.cos θ : ℂ) ∧
        Complex.sin ((- (e : ℂ)) * (θ : ℂ)) = - (e : ℂ) * (Real.sin θ : ℂ) := by
      rcases he' with h | h <;> simp [h, Complex.cos_neg, Complex.sin_neg]
    rw [Int.cast_neg, Complex.exp_mul_I, hpair.1, hpair.2]
    dsimp [g, k]
    push_cast
    ring
  rw [fourierCoeff_eq_intervalIntegral _ _ (-Real.pi), hperiod]
  simp_rw [hfun]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  · change _ * ((↑(∫ θ in -Real.pi..Real.pi, g θ) : ℂ) + _ *
      (↑(∫ θ in -Real.pi..Real.pi, k θ) : ℂ)) = _
    rw [show (∫ θ in -Real.pi..Real.pi, k θ) = 0 from inverse_square_centered_first_sine c]
    simp [g]
  · exact (Complex.continuous_ofReal.comp hg).intervalIntegrable _ _
  · exact ((Complex.continuous_ofReal.comp hk).const_mul _).intervalIntegrable _ _

/-- Ordinary averaging preserves the exact real first Fourier coefficient. -/
theorem averaged_centered_inverse_square_fourier_first
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (hμ : μ ≠ 0)
    (c : Ω → ℝ) (h₀ : ∀ x, 0 < c x) (h₁ : ∀ x, c x < 1)
    (hI : Integrable
      (fun x => ∫ θ in -Real.pi..Real.pi, Real.cos θ / (1 + c x * Real.cos θ) ^ 2) μ) :
    ∃ r : ℝ, r < 0 ∧ ∀ e : ℤ, e = 1 ∨ e = -1 →
      (∫ x, fourierCoeff (centeredInverseSquareStretch (c x)) e ∂μ) = (r : ℂ) := by
  refine ⟨_, mul_neg_of_pos_of_neg (by positivity : 0 < 1 / (2 * Real.pi))
    (averaged_inverse_square_centered_first_negative μ hμ c h₀ h₁ hI), ?_⟩
  intro e he
  simp_rw [centered_inverse_square_fourier_first _ (h₀ _) (h₁ _) e he]
  rw [integral_complex_ofReal, integral_const_mul]

/-- In the actual finite product of the truncated medium profile and the
active profile, the active positive mean preserves the first medium coefficient. -/
theorem no_common_mirror_for_layer_product
    {Q N L : ℤ} (hQ : 0 < Q) (hN : Q * (L + 1) < N) (hL : 1 ≤ L)
    {w₀ : ℝ} (hw₀ : Irrational w₀) {a b : ℝ} (hb : b ≠ 0)
    (S : Finset ℤ) (hS : 0 ∈ S) (d : ℤ → ℝ) (hd : 0 < d 0)
    (m : ℤ → ℝ) (hm : m 1 = m (-1)) (hm₀ : m 1 ≠ 0) :
    let active := longitudePolynomial ({-1, 0, 1} : Finset ℤ) (fun n => N * n)
      (fun n => if n = 0 then (a : ℂ) else (b : ℂ))
    let medium := longitudePolynomial (Finset.Icc (-L) L) (fun j => Q * j)
      (fun j => (m j : ℂ) * longitudePhase (-(j : ℝ) * w₀))
    let longitudinal := longitudePolynomial S (fun n => N * n) (fun n => (d n : ℂ))
    ¬ ∃ z₀ : ℝ, (∀ z : AddCircle (1 : ℝ), active (↑(2 * z₀) - z) = active z) ∧
      (∀ z : AddCircle (1 : ℝ), medium (↑(2 * z₀) - z) * longitudinal (↑(2 * z₀) - z) =
        medium z * longitudinal z) := by
  dsimp only
  let P := (Finset.Icc (-L) L).product S
  have hP (p : ℤ × ℤ) (hp : p ∈ P) : |p.1| ≤ L := by
    have hp₁ := (Finset.mem_Icc.mp (Finset.mem_product.mp hp).1)
    exact abs_le.mpr hp₁
  have hp : ((1 : ℤ), (0 : ℤ)) ∈ P := Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega, hL⟩, hS⟩
  have hn : ((-1 : ℤ), (0 : ℤ)) ∈ P := Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hS⟩
  have hmixed (z : AddCircle (1 : ℝ)) :
      longitudePolynomial P (fun p => Q * p.1 + N * p.2)
        (fun p => (↑(m p.1 * d p.2) : ℂ) * longitudePhase (-(p.1 : ℝ) * w₀)) z =
      longitudePolynomial (Finset.Icc (-L) L) (fun j => Q * j)
        (fun j => (m j : ℂ) * longitudePhase (-(j : ℝ) * w₀)) z *
      longitudePolynomial S (fun n => N * n) (fun n => (d n : ℂ)) z := by
    dsimp only [longitudePolynomial, P]
    refine (Finset.sum_product (Finset.Icc (-L) L) S
      (fun p : ℤ × ℤ => (↑(m p.1 * d p.2) : ℂ) * longitudePhase (-(p.1 : ℝ) * w₀) *
        fourier (Q * p.1 + N * p.2) z)).trans ?_
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [fourier_add, Complex.ofReal_mul]
    ring
  intro h
  apply no_common_longitude_mirror hQ hN hL hw₀ hb P hP hp hn (fun p => m p.1 * d p.2)
    (by simpa using congrArg (fun x => x * d 0) hm) (mul_ne_zero hm₀ hd.ne')
  obtain ⟨z₀, h₁, h₂⟩ := h
  exact ⟨z₀, h₁, fun z => by simpa only [hmixed] using h₂ z⟩

end PeriodicAcoustic

