import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Finite-order scale gain and exact double-pole rigidity of the complete fast mean. -/

noncomputable section

open Filter Set Polynomial
open scoped BigOperators Topology

namespace PeriodicAcoustic.R088

theorem finite_order_carrier_gain {α : ℝ} (hα : α < 1) :
    ∃ K : ℕ, 0 < (K : ℝ) + 1 - ((K : ℝ) + 2)*α ∧
      Tendsto (fun d : ℝ => (d^(-α)) * (d * d^(-α))^(K+1)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (α/(1-α))
  have hpos : 0 < (K : ℝ) + 1 - ((K : ℝ) + 2)*α := by
    have h := (div_lt_iff₀ (sub_pos.mpr hα)).mp hK
    nlinarith
  refine ⟨K, hpos, ?_⟩
  have hlim : Tendsto (fun d : ℝ => d^((K : ℝ)+1-((K : ℝ)+2)*α)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousWithinAt (fun d : ℝ => d^((K : ℝ)+1-((K : ℝ)+2)*α))
        (Ioi (0 : ℝ)) 0 :=
      (Real.continuousAt_rpow_const (0 : ℝ) _ (.inr hpos.le)).continuousWithinAt
    simpa only [ContinuousWithinAt, Real.zero_rpow hpos.ne'] using hc
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with d hd
  have hd' : 0 < d := hd
  have hstep : d*d^(-α) = d^(1-α) := by
    rw [sub_eq_add_neg, Real.rpow_add hd', Real.rpow_one]
  rw [hstep, ← Real.rpow_natCast, ← Real.rpow_mul hd'.le, ← Real.rpow_add hd']
  congr 1
  push_cast
  ring

/-- A carrier bounded by a fixed multiple of a sublinear power has the
same vanishing rescaled error as the exact power. -/
theorem finite_order_comparable_carrier_gain {α : ℝ} (hα : α < 1)
    (N : ℝ → ℝ) {C : ℝ} (hC : 0 < C)
    (hN : ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 ≤ N d ∧ N d ≤ C*d^(-α)) :
    ∃ K : ℕ, Tendsto (fun d : ℝ => N d * (d*N d)^(K+1)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨K,_,hK⟩ := finite_order_carrier_gain hα
  refine ⟨K,?_⟩
  have hupper : Tendsto (fun d : ℝ => (C*d^(-α))*(d*(C*d^(-α)))^(K+1))
      (𝓝[>] 0) (𝓝 0) := by
    have heq (d : ℝ) :
        (C*d^(-α))*(d*(C*d^(-α)))^(K+1) =
          C^(K+2)*(d^(-α)*(d*d^(-α))^(K+1)) := by
      rw [show d*(C*d^(-α)) = C*(d*d^(-α)) by ring, mul_pow,
        show C^(K+2) = C*C^(K+1) from pow_succ' C (K+1)]
      ring
    simpa only [heq, mul_zero] using hK.const_mul (C^(K+2))
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [hN, self_mem_nhdsWithin] with d hd hde
    exact mul_nonneg hd.1 (pow_nonneg (mul_nonneg (le_of_lt hde) hd.1) _)
  · filter_upwards [hN, self_mem_nhdsWithin] with d hd hde
    have hd0 : 0 ≤ d := le_of_lt hde
    exact mul_le_mul hd.2
      (pow_le_pow_left₀ (mul_nonneg hd0 hd.1) (mul_le_mul_of_nonneg_left hd.2 hd0) _)
      (pow_nonneg (mul_nonneg hd0 hd.1) _) (mul_nonneg hC.le (Real.rpow_nonneg hd0 _))

def pairedResponse (m z : ℂ) : ℂ :=
  ((1+z/m)^2)⁻¹ + ((1-z/m)^2)⁻¹

private theorem pairedResponse_fraction (m z : ℂ) (hm : m ≠ 0) (hz : m^2-z^2 ≠ 0) :
    pairedResponse m z = 2*m^2*(m^2+z^2)/(m^2-z^2)^2 := by
  have hp : m+z ≠ 0 := by
    intro h
    apply hz
    linear_combination (m-z)*h
  have hn : m-z ≠ 0 := by
    intro h
    apply hz
    linear_combination (m+z)*h
  have h1 : 1+z/m = (m+z)/m := by field_simp
  have h2 : 1-z/m = (m-z)/m := by field_simp
  rw [pairedResponse, h1, h2]
  field_simp [hm,hp,hn,hz]
  ring

private def probeDenom (m : ℂ) : ℂ[X] := (C m^2-X^2)^2
private def probeNumer (m : ℂ) : ℂ[X] := C 2 * C m^2 * (C m^2+X^2)

private def probePolynomial {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m c : ι → ℂ) : ℂ[X] :=
  ∑ j, C (c j) * probeNumer (m j) * ∏ k ∈ Finset.univ.erase j, probeDenom (m k)

private theorem eval_probePolynomial {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m c : ι → ℂ) (z : ℂ) :
    (probePolynomial m c).eval z =
      ∑ j, c j * (2*(m j)^2*((m j)^2+z^2)) *
        ∏ k ∈ Finset.univ.erase j, ((m k)^2-z^2)^2 := by
  simp only [probePolynomial, probeNumer, probeDenom, eval_finsetSum, eval_prod,
    eval_mul, eval_pow, eval_sub, eval_add, eval_C, eval_X]

/-- Values of the complete quadratic coefficient on any infinite subset
of an admissible branch determine each squared tone amplitude. -/
theorem toneSquares_eq_of_equal_complete_mean {ι : Type*} [Fintype ι]
    (m : ι → ℝ) (hm : ∀ j, 0 < m j) (hdistinct : Function.Injective m)
    (a b : ι → ℝ) {S : Set ℂ} (hS : S.Infinite)
    (hregular : ∀ z ∈ S, ∀ j, (m j : ℂ)^2-z^2 ≠ 0)
    (heq : ∀ z ∈ S, ∑ j, (a j : ℂ)^2 * pairedResponse (m j) z =
      ∑ j, (b j : ℂ)^2 * pairedResponse (m j) z) :
    ∀ j, (a j)^2 = (b j)^2 := by
  classical
  let mC (j : ι) : ℂ := m j
  let c (j : ι) : ℂ := (a j : ℂ)^2-(b j : ℂ)^2
  have hmC (j : ι) : mC j ≠ 0 := Complex.ofReal_ne_zero.mpr (hm j).ne'
  have hp : probePolynomial mC c = 0 := by
    apply eq_zero_of_infinite_isRoot
    refine hS.mono ?_
    intro z hz
    change (probePolynomial mC c).eval z = 0
    have hzero : (∑ j, c j*pairedResponse (mC j) z) = 0 := by
      simp only [c,mC,sub_mul,Finset.sum_sub_distrib,heq z hz,sub_self]
    let D (j : ι) := ((mC j)^2-z^2)^2
    have hd (j : ι) : D j ≠ 0 := pow_ne_zero _ (hregular z hz j)
    calc
      _ = (∑ j, c j * pairedResponse (mC j) z) * ∏ k, D k := by
        rw [eval_probePolynomial, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        rw [pairedResponse_fraction _ _ (hmC j) (hregular z hz j),
          ← Finset.mul_prod_erase Finset.univ D (Finset.mem_univ j)]
        let N := 2*(mC j)^2*((mC j)^2+z^2)
        let P := ∏ k ∈ Finset.univ.erase j, D k
        change c j*N*P = c j*(N/D j)*(D j*P)
        calc
          _ = c j * ((N/D j)*D j) * P := by rw [div_mul_cancel₀ _ (hd j)]
          _ = _ := by ac_rfl
      _ = 0 := by rw [hzero, zero_mul]
  intro i
  have hsq (k : ι) (hk : k ≠ i) : (mC k)^2-(mC i)^2 ≠ 0 := by
    intro h
    have hr : (m k)^2 = (m i)^2 := by
      have hc := sub_eq_zero.mp h
      dsimp only [mC] at hc
      exact_mod_cast hc
    have he : m k = m i := by
      rcases lt_trichotomy (m k) (m i) with hlt | he | hgt
      · nlinarith only [hr, mul_pos (sub_pos.mpr hlt) (add_pos (hm k) (hm i))]
      · exact he
      · nlinarith only [hr, mul_pos (sub_pos.mpr hgt) (add_pos (hm k) (hm i))]
    exact hk (hdistinct he)
  have hpval : (probePolynomial mC c).eval (mC i) = 0 := by simp [hp]
  rw [eval_probePolynomial, Finset.sum_eq_single i] at hpval
  · have hn : 2*(mC i)^2*((mC i)^2+(mC i)^2) ≠ 0 := by
      rw [← two_mul]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (hmC i)))
        (mul_ne_zero (by norm_num) (pow_ne_zero _ (hmC i)))
    have hprod : (∏ k ∈ Finset.univ.erase i, ((mC k)^2-(mC i)^2)^2) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k hk => pow_ne_zero _ (hsq k (Finset.ne_of_mem_erase hk))
    have hz := (mul_eq_zero.mp ((mul_eq_zero.mp hpval).resolve_right hprod)).resolve_right hn
    exact_mod_cast (sub_eq_zero.mp hz)
  · intro j _ hj
    have hz : (∏ k ∈ Finset.univ.erase j, ((mC k)^2-(mC i)^2)^2) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hj,Finset.mem_univ i⟩) (by simp)
    simp [hz]
  · simp

end PeriodicAcoustic.R088
