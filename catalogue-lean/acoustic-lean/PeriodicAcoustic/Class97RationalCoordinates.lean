import PeriodicAcoustic.Class97ReflectionDenominators
import PeriodicAcoustic.CoordinateScalarConductivity

/-! Rational Fourier coordinates and their common clearing factor. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class97

open Class31

/-- A quotient of finite Laurent expansions whose denominator has no torus zeros. -/
def RationalFourier (f : Cell → ℂ) : Prop :=
  ∃ p q : Cell → ℂ, FiniteComplexFourier p ∧ FiniteComplexFourier q ∧
    (∀ x, q x ≠ 0) ∧ ∀ x, f x = p x / q x

namespace RationalFourier

theorem of_finite {f : Cell → ℂ} (h : FiniteComplexFourier f) : RationalFourier f :=
  ⟨f, fun _ => 1, h, FiniteComplexFourier.constant 1, fun _ => one_ne_zero,
    fun x => (div_one (f x)).symm⟩

theorem constant (c : ℂ) : RationalFourier (fun _ => c) :=
  of_finite (FiniteComplexFourier.constant c)

theorem add {f g : Cell → ℂ} (hf : RationalFourier f) (hg : RationalFourier g) :
    RationalFourier (fun x => f x + g x) := by
  obtain ⟨p, q, hp, hq, hq0, he⟩ := hf
  obtain ⟨r, s, hr, hs, hs0, hf⟩ := hg
  refine ⟨fun x => p x * s x + r x * q x, fun x => q x * s x,
    (hp.mul hs).add (hr.mul hq), hq.mul hs, fun x => mul_ne_zero (hq0 x) (hs0 x), ?_⟩
  intro x
  change f x + g x = _
  rw [he x, hf x]
  field_simp [hq0 x, hs0 x]

theorem mul {f g : Cell → ℂ} (hf : RationalFourier f) (hg : RationalFourier g) :
    RationalFourier (fun x => f x * g x) := by
  obtain ⟨p, q, hp, hq, hq0, he⟩ := hf
  obtain ⟨r, s, hr, hs, hs0, hf⟩ := hg
  refine ⟨fun x => p x * r x, fun x => q x * s x, hp.mul hr, hq.mul hs,
    fun x => mul_ne_zero (hq0 x) (hs0 x), fun x => ?_⟩
  change f x * g x = _
  rw [he x, hf x, div_mul_div_comm]

theorem inv {f : Cell → ℂ} (hf : RationalFourier f) (h0 : ∀ x, f x ≠ 0) :
    RationalFourier (fun x => (f x)⁻¹) := by
  obtain ⟨p, q, hp, hq, _, he⟩ := hf
  refine ⟨q, p, hq, hp, fun x => ?_, fun x => ?_⟩
  · intro hx
    exact h0 x (by rw [he, hx, zero_div])
  · change (f x)⁻¹ = _
    rw [he x, inv_div]

theorem div {f g : Cell → ℂ} (hf : RationalFourier f) (hg : RationalFourier g)
    (h0 : ∀ x, g x ≠ 0) : RationalFourier (fun x => f x / g x) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv h0)

theorem pow {f : Cell → ℂ} (hf : RationalFourier f) (n : ℕ) :
    RationalFourier (fun x => (f x) ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using constant 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem zpow {f : Cell → ℂ} (hf : RationalFourier f) (h0 : ∀ x, f x ≠ 0) (n : ℤ) :
    RationalFourier (fun x => (f x) ^ n) := by
  cases n with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hf.pow n
  | negSucc n =>
      simpa only [zpow_negSucc, inv_pow] using (hf.inv h0).pow (n + 1)

theorem finset_sum {ι : Type*} (S : Finset ι) (f : ι → Cell → ℂ)
    (hf : ∀ i ∈ S, RationalFourier (f i)) : RationalFourier (fun x => ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using constant 0
  | insert a S ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self _ _)).add
        (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)))

private theorem finite_fourier_finset_prod {ι : Type*} (S : Finset ι) (f : ι → Cell → ℂ)
    (hf : ∀ i ∈ S, FiniteComplexFourier (f i)) : FiniteComplexFourier (fun x => ∏ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using FiniteComplexFourier.constant 1
  | insert a S ha ih =>
      simp only [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self _ _)).mul
        (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)))

theorem finset_prod {ι : Type*} (S : Finset ι) (f : ι → Cell → ℂ)
    (hf : ∀ i ∈ S, RationalFourier (f i)) : RationalFourier (fun x => ∏ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using constant 1
  | insert a S ha ih =>
      simp only [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self _ _)).mul
        (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)))

theorem matrix_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Cell → Matrix ι ι ℂ) (hD : ∀ i j, RationalFourier (fun x => D x i j)) :
    RationalFourier (fun x => (D x).det) := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact finset_sum Finset.univ _ (fun σ _ =>
    (constant _).mul (finset_prod Finset.univ _ (fun j _ => hD (σ j) j)))

theorem matrix_mul {ι κ ν : Type*} [Fintype κ]
    (A : Cell → Matrix ι κ ℂ) (B : Cell → Matrix κ ν ℂ)
    (hA : ∀ i j, RationalFourier (fun x => A x i j))
    (hB : ∀ i j, RationalFourier (fun x => B x i j)) (i j) :
    RationalFourier (fun x => (A x * B x) i j) := by
  simp only [Matrix.mul_apply]
  exact finset_sum Finset.univ _ (fun k _ => (hA i k).mul (hB k j))

theorem matrix_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Cell → Matrix ι ι ℂ) (hD : ∀ i j, RationalFourier (fun x => D x i j))
    (h0 : ∀ x, (D x).det ≠ 0) (i j) :
    RationalFourier (fun x => ((D x)⁻¹) i j) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  apply ((matrix_det D hD).inv h0).mul
  apply matrix_det
  intro p q
  by_cases h : p = j
  · simp only [h, Matrix.updateRow_self]
    exact constant _
  · simp only [Matrix.updateRow_ne h]
    exact hD p q

/-- A single denominator simultaneously clears every real member of a finite
family, with a strictly positive real squared-modulus multiplier. -/
theorem exists_common_squared_denominator {ι : Type*} [Fintype ι] (f : ι → Cell → ℝ)
    (hf : ∀ i, RationalFourier (fun x => (f i x : ℂ))) :
    ∃ Q : Cell → ℂ, FiniteComplexFourier Q ∧ (∀ x, Q x ≠ 0) ∧
      (∀ i, FiniteRealFourier (fun x => Complex.normSq (Q x) * f i x)) := by
  classical
  choose p q hp hq hq0 he using hf
  let Q x := ∏ i, q i x
  refine ⟨Q, finite_fourier_finset_prod Finset.univ q (fun i _ => hq i), ?_, fun i => ?_⟩
  · intro x
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hq0 i x
  · let P x := p i x * ∏ j ∈ (Finset.univ : Finset ι).erase i, q j x
    have hP : FiniteComplexFourier P :=
      (hp i).mul (finite_fourier_finset_prod _ q (fun j _ => hq j))
    have hQ : FiniteComplexFourier Q := finite_fourier_finset_prod Finset.univ q (fun j _ => hq j)
    have hEq (x : Cell) : Complex.normSq (Q x) * f i x = (P x * conj (Q x)).re := by
      have hpx : (f i x : ℂ) * Q x = P x := by
        dsimp [Q, P]
        rw [← Finset.mul_prod_erase Finset.univ (fun j => q j x) (Finset.mem_univ i),
          ← mul_assoc, show (f i x : ℂ) = p i x / q i x from he i x,
          div_mul_cancel₀ _ (hq0 i x)]
      have h := congrArg Complex.re (congrArg (fun z => z * conj (Q x)) hpx)
      rw [mul_assoc, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm] at h
      exact h
    simpa only [hEq] using (hP.mul hQ.conjugate).re

/-- A genuine coordinate derivative of a rational Fourier function is rational. -/
theorem coordinateDerivative {f : Cell → ℂ} (h : RationalFourier f) (j : Fin 3) :
    RationalFourier (coordinateDeriv j f) := by
  obtain ⟨p, q, hp, hq, hq0, he⟩ := h
  have hp' := hp.coordinateDerivative j
  have hq' := hq.coordinateDerivative j
  refine ⟨fun x => coordinateDeriv j p x * q x - p x * coordinateDeriv j q x,
    fun x => (q x)^2, (hp'.mul hq).sub (hp.mul hq'), hq.pow 2, fun x => pow_ne_zero 2 (hq0 x), ?_⟩
  intro x
  change deriv (fun t : ℝ => f (x + coordinateShift j t)) 0 =
    (coordinateDeriv j p x * q x - p x * coordinateDeriv j q x) / (q x)^2
  simp_rw [he]
  have dp := hp.smooth.hasDerivAt_translate x j 0
  have dq := hq.smooth.hasDerivAt_translate x j 0
  have hqAt : q (x + coordinateShift j 0) ≠ 0 := by
    simpa only [coordinateShift_zero, add_zero] using (hq0 x)
  have hd := (dp.div dq hqAt).deriv
  change deriv (fun t : ℝ => p (x + coordinateShift j t) / q (x + coordinateShift j t)) 0 = _ at hd
  simpa only [coordinateShift_zero, add_zero] using hd

end RationalFourier

end PeriodicAcoustic.Class97
