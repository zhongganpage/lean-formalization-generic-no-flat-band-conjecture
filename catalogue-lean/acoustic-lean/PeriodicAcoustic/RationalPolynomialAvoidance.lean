import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Data.Finsupp.Encodable
import Mathlib.RingTheory.Algebraic.Defs

/-! Exact rational certificates that integer polynomials have no root on a
closed interval in `(-1,1)`. Used in the amplitude selection of Class 116. -/

open Set Polynomial
open scoped BigOperators

namespace PeriodicAcoustic
namespace RationalPolynomialAvoidance

/-- An upper bound on the change in a polynomial per unit change of its
argument, for arguments of absolute value at most one. -/
def lipBound (p : ℤ[X]) : ℚ :=
  ∑ n ∈ p.support, (n : ℚ) * |(p.coeff n : ℚ)|

theorem lipBound_nonneg (p : ℤ[X]) : 0 ≤ lipBound p :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)

private theorem lipBound_cast (p : ℤ[X]) :
    (lipBound p : ℝ) = ∑ n ∈ p.support, (n : ℝ) * |(p.coeff n : ℝ)| := by
  unfold lipBound
  push_cast
  rfl

theorem abs_aeval_sub_le (p : ℤ[X]) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |aeval x p - aeval y p| ≤ (lipBound p : ℝ) * |x - y| := by
  rw [lipBound_cast, Finset.sum_mul, aeval_def, aeval_def, eval₂_eq_sum, eval₂_eq_sum]
  unfold Polynomial.sum
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  change |(p.coeff n : ℝ) * x ^ n - (p.coeff n : ℝ) * y ^ n| ≤ _
  rw [← mul_sub, abs_mul]
  have hpow : |x ^ n - y ^ n| ≤ |x - y| * (n : ℝ) := by
    refine (abs_pow_sub_pow_le x y n).trans ?_
    exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
      (pow_le_one₀ (le_trans (abs_nonneg x) (le_max_left _ _)) (max_le hx hy))
  calc
    _ ≤ |(p.coeff n : ℝ)| * (|x - y| * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
    _ = _ := by ring

/-- A rational lower bound for the absolute value on the whole interval,
obtained from the value at its left endpoint. -/
def margin (p : ℤ[X]) (lo hi : ℚ) : ℚ :=
  |p.eval₂ (Int.castRingHom ℚ) lo| - lipBound p * (hi - lo)

def check (p : ℤ[X]) (lo hi : ℚ) : Bool :=
  decide (-1 < lo ∧ lo ≤ hi ∧ hi < 1 ∧ 0 < margin p lo hi)

theorem check_iff (p : ℤ[X]) (lo hi : ℚ) :
    check p lo hi = true ↔ -1 < lo ∧ lo ≤ hi ∧ hi < 1 ∧ 0 < margin p lo hi := by
  simp [check]

private theorem eval₂_rat_cast (p : ℤ[X]) (q : ℚ) :
    Rat.cast (p.eval₂ (Int.castRingHom ℚ) q) = aeval (q : ℝ) p := by
  rw [aeval_def, eval₂_eq_sum, eval₂_eq_sum]
  unfold Polynomial.sum
  push_cast
  rfl

theorem margin_cast (p : ℤ[X]) (lo hi : ℚ) :
    (margin p lo hi : ℝ) =
      |aeval (lo : ℝ) p| - (lipBound p : ℝ) * ((hi : ℝ) - (lo : ℝ)) := by
  unfold margin
  rw [Rat.cast_sub, Rat.cast_abs, Rat.cast_mul, Rat.cast_sub, eval₂_rat_cast]

theorem margin_le_abs_aeval (p : ℤ[X]) {lo hi : ℚ} {x : ℝ}
    (hlo : -1 < lo) (hhi : hi < 1) (hx : x ∈ Icc (lo : ℝ) (hi : ℝ)) :
    (margin p lo hi : ℝ) ≤ |aeval x p| := by
  have hlor : (-1 : ℝ) < lo := by exact_mod_cast hlo
  have hhir : (hi : ℝ) < 1 := by exact_mod_cast hhi
  have hp := abs_aeval_sub_le p (abs_le.mpr ⟨hlor.le, hx.1.trans (hx.2.trans hhir.le)⟩)
    (abs_le.mpr ⟨hlor.le.trans hx.1, hx.2.trans hhir.le⟩)
  have habs := (abs_sub_abs_le_abs_sub (aeval (lo : ℝ) p) (aeval x p)).trans hp
  have hlip : (0 : ℝ) ≤ lipBound p := by exact_mod_cast lipBound_nonneg p
  rw [abs_of_nonpos (sub_nonpos.mpr hx.1)] at habs
  have hd := mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 (lo : ℝ)) hlip
  rw [margin_cast]
  linarith

/-- A passing rational comparison certifies nonvanishing at every real
argument in the closed interval, including both endpoints. -/
theorem aeval_ne_zero_of_check (p : ℤ[X]) {lo hi : ℚ} {x : ℝ}
    (h : check p lo hi = true) (hx : x ∈ Icc (lo : ℝ) (hi : ℝ)) : aeval x p ≠ 0 := by
  obtain ⟨hlo,_,hhi,hm⟩ := (check_iff p lo hi).mp h
  have hm' : (0 : ℝ) < margin p lo hi := by exact_mod_cast hm
  exact abs_pos.mp (hm'.trans_le (margin_le_abs_aeval p hlo hhi hx))

/-- Restricting a passing interval preserves the same rational check.
The possible loss in the endpoint value is bounded by the amount of
interval removed on the left. -/
theorem check_of_check_of_subset (p : ℤ[X]) {lo hi l r : ℚ}
    (h : check p lo hi = true) (hlo : lo ≤ l) (hlr : l ≤ r) (hhi : r ≤ hi) :
    check p l r = true := by
  obtain ⟨hL,_,hR,hm⟩ := (check_iff p lo hi).mp h
  refine (check_iff p l r).mpr ⟨hL.trans_le hlo, hlr, hhi.trans_lt hR, ?_⟩
  suffices hbound : (margin p lo hi : ℝ) ≤ margin p l r by
    have hmr : (0 : ℝ) < margin p lo hi := by exact_mod_cast hm
    exact_mod_cast hmr.trans_le hbound
  have hloR : (lo : ℝ) ≤ l := by exact_mod_cast hlo
  have hhiR : (r : ℝ) ≤ hi := by exact_mod_cast hhi
  have hl₁ : |(l : ℝ)| ≤ 1 := by
    rw [abs_le]
    exact_mod_cast show -1 ≤ l ∧ l ≤ 1 from
      ⟨hL.le.trans hlo, hlr.trans (hhi.trans hR.le)⟩
  have hlo₁ : |(lo : ℝ)| ≤ 1 := by
    rw [abs_le]
    exact_mod_cast show -1 ≤ lo ∧ lo ≤ 1 from
      ⟨hL.le, hlo.trans (hlr.trans (hhi.trans hR.le))⟩
  have hv := (abs_sub_abs_le_abs_sub (aeval (lo : ℝ) p) (aeval (l : ℝ) p)).trans
    (abs_aeval_sub_le p hlo₁ hl₁)
  rw [abs_of_nonpos (sub_nonpos.mpr hloR), neg_sub, mul_sub] at hv
  have hLip : (0 : ℝ) ≤ lipBound p := by exact_mod_cast lipBound_nonneg p
  have hh := mul_le_mul_of_nonneg_left hhiR hLip
  simp only [margin_cast, mul_sub]
  linarith

/-- At any real point where a polynomial is nonzero, the rational check
passes on arbitrarily small intervals strictly bracketing that point. -/
theorem exists_check_bracket (p : ℤ[X]) {a b x : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1)
    (hax : a < x) (hxb : x < b) (hp : aeval x p ≠ 0) :
    ∃ lo hi : ℚ, a < (lo : ℝ) ∧ (lo : ℝ) < x ∧ x < (hi : ℝ) ∧
      (hi : ℝ) < b ∧ check p lo hi = true := by
  let L : ℝ := lipBound p
  let v : ℝ := |aeval x p|
  have hL : 0 ≤ L := by dsimp [L]; exact_mod_cast lipBound_nonneg p
  have hv : 0 < v := abs_pos.mpr hp
  let d := min (x-a) (min (b-x) (v/(4*(L+1))))
  have hd : 0 < d := lt_min (sub_pos.mpr hax)
    (lt_min (sub_pos.mpr hxb) (div_pos hv (by positivity)))
  have hda : d ≤ x-a := min_le_left _ _
  have hdb : d ≤ b-x := (min_le_right _ _).trans (min_le_left _ _)
  have hdv : d ≤ v/(4*(L+1)) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨lo,hlo,hlox⟩ := exists_rat_btwn (sub_lt_self x hd)
  obtain ⟨hi,hxhi,hhi⟩ := exists_rat_btwn (lt_add_of_pos_right x hd)
  have hal : a < (lo : ℝ) := by linarith
  have hrb : (hi : ℝ) < b := by linarith
  refine ⟨lo,hi,hal,hlox,hxhi,hrb,(check_iff p lo hi).mpr ⟨?_,?_,?_,?_⟩⟩
  · exact_mod_cast ha.trans_lt hal
  · exact_mod_cast (hlox.trans hxhi).le
  · exact_mod_cast hrb.trans_le hb
  have hlo₁ : |(lo : ℝ)| ≤ 1 :=
    abs_le.mpr ⟨ha.trans hal.le, hlox.le.trans (hxb.le.trans hb)⟩
  have hx₁ : |x| ≤ 1 := abs_le.mpr ⟨ha.trans hax.le, hxb.le.trans hb⟩
  have hLipD : L*d ≤ v/4 := by
    have hL' : 0 < L+1 := by positivity
    have hd' := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hL')).mp hdv
    nlinarith only [hd', hd.le]
  have hchange := (abs_sub_abs_le_abs_sub (aeval x p) (aeval (lo : ℝ) p)).trans
    (abs_aeval_sub_le p hx₁ hlo₁)
  rw [abs_of_nonneg (sub_nonneg.mpr hlox.le)] at hchange
  change v - |aeval (lo : ℝ) p| ≤ L * (x - (lo : ℝ)) at hchange
  have hNear := mul_le_mul_of_nonneg_left (show x-(lo : ℝ) ≤ d by linarith) hL
  have hWidth := mul_le_mul_of_nonneg_left (show (hi : ℝ)-(lo : ℝ) ≤ d+d by linarith) hL
  rw [mul_add] at hWidth
  have hMargin : (0 : ℝ) < margin p lo hi := by
    rw [margin_cast]
    change 0 < |aeval (lo : ℝ) p| - L * ((hi : ℝ) - (lo : ℝ))
    linarith
  exact_mod_cast hMargin

/-- The finite list of polynomial tests used at a single search stage. -/
def checkAll (polynomials : List ℤ[X]) (lo hi : ℚ) : Bool :=
  polynomials.all fun p => check p lo hi

theorem aeval_ne_zero_of_checkAll {polynomials : List ℤ[X]} {lo hi : ℚ} {x : ℝ}
    (h : checkAll polynomials lo hi = true) (hx : x ∈ Icc (lo : ℝ) (hi : ℝ))
    {p : ℤ[X]} (hp : p ∈ polynomials) : aeval x p ≠ 0 :=
  aeval_ne_zero_of_check p (List.all_eq_true.mp h p hp) hx

theorem checkAll_of_checkAll_of_subset {polynomials : List ℤ[X]} {lo hi l r : ℚ}
    (h : checkAll polynomials lo hi = true) (hlo : lo ≤ l) (hlr : l ≤ r) (hhi : r ≤ hi) :
    checkAll polynomials l r = true := by
  apply List.all_eq_true.mpr
  intro p hp
  exact check_of_check_of_subset p (List.all_eq_true.mp h p hp) hlo hlr hhi

/-- Every real point avoiding the roots of the current finite list admits a
passing rational bracket strictly inside any prescribed neighborhood. -/
theorem exists_checkAll_bracket (polynomials : List ℤ[X]) {a b x : ℝ}
    (ha : -1 ≤ a) (hb : b ≤ 1) (hax : a < x) (hxb : x < b)
    (hp : ∀ p ∈ polynomials, aeval x p ≠ 0) :
    ∃ lo hi : ℚ, a < (lo : ℝ) ∧ (lo : ℝ) < x ∧ x < (hi : ℝ) ∧
      (hi : ℝ) < b ∧ checkAll polynomials lo hi = true := by
  induction polynomials with
  | nil =>
    obtain ⟨lo,hal,hlx⟩ := exists_rat_btwn hax
    obtain ⟨hi,hxr,hrb⟩ := exists_rat_btwn hxb
    exact ⟨lo,hi,hal,hlx,hxr,hrb,rfl⟩
  | cons p ps ih =>
    obtain ⟨lo,hi,hal,hlx,hxr,hrb,hps⟩ := ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
    obtain ⟨l,r,hll,hlx',hxr',hrr,hp'⟩ :=
      exists_check_bracket p (ha.trans hal.le) (hrb.le.trans hb) hlx hxr
        (hp p (List.mem_cons_self))
    refine ⟨l,r,hal.trans hll,hlx',hxr',hrr.trans hrb,List.all_eq_true.mpr ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp'
    · exact check_of_check_of_subset q (List.all_eq_true.mp hps q hq)
        (by exact_mod_cast hll.le) (by exact_mod_cast (hlx'.trans hxr').le)
        (by exact_mod_cast hrr.le)

private def polynomialCode (p : ℤ[X]) : ℕ :=
  Encodable.encode p.toFinsupp.coeff

private def decodePolynomial (n : ℕ) : Option ℤ[X] :=
  (Encodable.decode (α := ℕ →₀ ℤ) n).map fun f =>
    Polynomial.ofFinsupp (AddMonoidAlgebra.ofCoeff f)

private theorem decodePolynomial_code (p : ℤ[X]) : decodePolynomial (polynomialCode p) = some p := by
  rw [decodePolynomial, polynomialCode, Encodable.encodek]
  rfl

/-- At stage `n`, test every nonzero integer polynomial whose code is
strictly less than `n`. The zero polynomial is skipped. -/
def tests (n : ℕ) : List ℤ[X] :=
  ((List.range n).filterMap decodePolynomial).filter fun p => p.support.Nonempty

private theorem mem_tests_of_code_lt {p : ℤ[X]} (hp : p ≠ 0) {n : ℕ}
    (hn : polynomialCode p < n) : p ∈ tests n := by
  exact List.mem_filter.mpr ⟨List.mem_filterMap.mpr
    ⟨polynomialCode p, List.mem_range.mpr hn, decodePolynomial_code p⟩,by simpa using hp⟩

theorem exists_mem_tests_of_ne_zero {p : ℤ[X]} (hp : p ≠ 0) : ∃ n, p ∈ tests n :=
  ⟨polynomialCode p + 1, mem_tests_of_code_lt hp (Nat.lt_succ_self _)⟩

theorem ne_zero_of_mem_tests {p : ℤ[X]} {n : ℕ} (hp : p ∈ tests n) : p ≠ 0 := by
  simpa using (List.mem_filter.mp hp).2

/-- A real point that belongs to a passing interval at each stage is
transcendental over the integers. -/
theorem transcendental_of_checkAll_tests {x : ℝ} {lo hi : ℕ → ℚ}
    (hCheck : ∀ n, checkAll (tests n) (lo n) (hi n) = true)
    (hMember : ∀ n, x ∈ Icc (lo n : ℝ) (hi n : ℝ)) : Transcendental ℤ x := by
  apply transcendental_iff.mpr
  intro p hroot
  by_contra hp
  obtain ⟨n,hn⟩ := exists_mem_tests_of_ne_zero hp
  exact aeval_ne_zero_of_checkAll (hCheck n) (hMember n) hn hroot

/-- The polynomial `X` given by its explicit integer coefficient data. -/
def examplePolynomial : ℤ[X] :=
  Polynomial.ofFinsupp (AddMonoidAlgebra.ofCoeff {
    support := {1}
    toFun := fun n => if 1 = n then 1 else 0
    mem_support_toFun := fun n => by
      rcases eq_or_ne n 1 with rfl | h
      · simp
      · simp [h,Ne.symm h] })

private theorem examplePolynomial_eq_X : examplePolynomial = X := by
  ext n
  rw [Polynomial.coeff_X]
  rfl

theorem sign_check_example_passes : check examplePolynomial (1/2) (3/4) = true := by
  rw [examplePolynomial_eq_X, check_iff]
  norm_num [margin, lipBound, Polynomial.support_X]

theorem sign_check_root_fails : check examplePolynomial (-1/4) (1/4) = false := by
  rw [examplePolynomial_eq_X, Bool.eq_false_iff]
  intro h
  have hm := ((check_iff _ _ _).mp h).2.2.2
  norm_num [margin, lipBound, Polynomial.support_X] at hm

end RationalPolynomialAvoidance
end PeriodicAcoustic
