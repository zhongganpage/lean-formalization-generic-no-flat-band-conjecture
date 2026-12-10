import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integer-endpoint intervals on the grid (2^{-72}mathbb Z).
Real containment certifies the rounded operations used by interval LDL. -/

namespace PeriodicAcoustic.Class52

/-- The endpoints are integer multiples of the grid unit (2^{-72}). -/
structure DyadicInterval where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq, BEq, Inhabited, Repr

namespace DyadicInterval

def scale : ℤ := 2 ^ 72

theorem scale_pos : 0 < scale := by
  unfold scale
  positivity

private theorem cast_scale_pos : 0 < (scale : ℝ) := by exact_mod_cast scale_pos

noncomputable def endpoint (a : ℤ) : ℝ := (a : ℝ) / (scale : ℝ)

def Contains (I : DyadicInterval) (x : ℝ) : Prop :=
  endpoint I.lo ≤ x ∧ x ≤ endpoint I.hi

/-- Integer division rounded down for either sign of the denominator. -/
def floorDiv (a b : ℤ) : ℤ :=
  if b < 0 then (-a) / (-b) else a / b

/-- Integer division rounded up for either sign of the denominator. -/
def ceilDiv (a b : ℤ) : ℤ := -floorDiv (-a) b

private theorem ediv_cast_le (a b : ℤ) (hb : 0 < b) :
    ((a / b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
  apply (le_div_iff₀ hbR).mpr
  exact_mod_cast Int.ediv_mul_le a hb.ne'

theorem floorDiv_cast_le (a b : ℤ) (hb : b ≠ 0) :
    (floorDiv a b : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  unfold floorDiv
  split
  · rename_i hneg
    simpa only [Int.cast_neg, neg_div_neg_eq] using ediv_cast_le (-a) (-b) (neg_pos.mpr hneg)
  · rename_i hnonneg
    exact ediv_cast_le a b (lt_of_le_of_ne (le_of_not_gt hnonneg) hb.symm)

theorem le_ceilDiv_cast (a b : ℤ) (hb : b ≠ 0) :
    (a : ℝ) / (b : ℝ) ≤ (ceilDiv a b : ℝ) := by
  simpa only [ceilDiv, Int.cast_neg, neg_div, neg_neg] using
    neg_le_neg (floorDiv_cast_le (-a) b hb)

/-- The exact interval of an integer. -/
def ofInt (z : ℤ) : DyadicInterval := ⟨z * scale, z * scale⟩

/-- The grid enclosure of an exact rational numerator and denominator. -/
def ofFraction (a b : ℤ) : DyadicInterval :=
  ⟨floorDiv (a * scale) b, ceilDiv (a * scale) b⟩

def add (I J : DyadicInterval) : DyadicInterval := ⟨I.lo + J.lo, I.hi + J.hi⟩

def neg (I : DyadicInterval) : DyadicInterval := ⟨-I.hi, -I.lo⟩

def sub (I J : DyadicInterval) : DyadicInterval := ⟨I.lo - J.hi, I.hi - J.lo⟩

private def productMin (I J : DyadicInterval) : ℤ :=
  min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi))

private def productMax (I J : DyadicInterval) : ℤ :=
  max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi))

/-- Round the smallest and largest endpoint products outward. -/
def mul (I J : DyadicInterval) : DyadicInterval :=
  ⟨floorDiv (productMin I J) scale, ceilDiv (productMax I J) scale⟩

/-- Take reciprocal endpoints in reverse order. Its containment theorem
requires the input interval to lie strictly on one side of zero. -/
def inv (I : DyadicInterval) : DyadicInterval :=
  ⟨floorDiv (scale ^ 2) I.hi, ceilDiv (scale ^ 2) I.lo⟩

theorem contains_ofInt (z : ℤ) : (ofInt z).Contains (z : ℝ) := by
  simp [Contains, ofInt, endpoint, cast_scale_pos.ne']

theorem contains_ofFraction (a b : ℤ) (hb : b ≠ 0) :
    (ofFraction a b).Contains ((a : ℝ) / (b : ℝ)) := by
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have hquot : (((a * scale : ℤ) : ℝ) / (b : ℝ)) / (scale : ℝ) = (a : ℝ) / (b : ℝ) := by
    rw [Int.cast_mul]
    field_simp [cast_scale_pos.ne', hbR]
  constructor
  · exact (div_le_div_of_nonneg_right (floorDiv_cast_le (a * scale) b hb)
      cast_scale_pos.le).trans_eq hquot
  · exact hquot.symm.trans_le (div_le_div_of_nonneg_right (le_ceilDiv_cast (a * scale) b hb)
      cast_scale_pos.le)

theorem contains_add {I J : DyadicInterval} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (I.add J).Contains (x + y) := by
  simpa only [Contains, add, endpoint, Int.cast_add, add_div] using
    And.intro (add_le_add hx.1 hy.1) (add_le_add hx.2 hy.2)

theorem contains_neg {I : DyadicInterval} {x : ℝ} (hx : I.Contains x) :
    I.neg.Contains (-x) := by
  simpa only [Contains, neg, endpoint, Int.cast_neg, neg_div] using
    And.intro (neg_le_neg hx.2) (neg_le_neg hx.1)

theorem contains_sub {I J : DyadicInterval} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (I.sub J).Contains (x - y) := by
  simpa only [Contains, sub, endpoint, Int.cast_sub, sub_div] using
    And.intro (sub_le_sub hx.1 hy.2) (sub_le_sub hx.2 hy.1)

private theorem mul_between {x lo hi : ℝ} (t : ℝ) (hx : lo ≤ x ∧ x ≤ hi) :
    min (lo * t) (hi * t) ≤ x * t ∧ x * t ≤ max (lo * t) (hi * t) := by
  rcases le_total 0 t with ht | ht
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hx.1 ht),
      (mul_le_mul_of_nonneg_right hx.2 ht).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hx.2 ht),
      (mul_le_mul_of_nonpos_right hx.1 ht).trans (le_max_left _ _)⟩

private theorem mul_corner_bounds {a b c d x y : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
      x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have ha : min (a * c) (a * d) ≤ a * y ∧ a * y ≤ max (a * c) (a * d) := by
    simpa only [mul_comm a] using mul_between a hy
  have hb : min (b * c) (b * d) ≤ b * y ∧ b * y ≤ max (b * c) (b * d) := by
    simpa only [mul_comm b] using mul_between b hy
  have h := mul_between y hx
  exact ⟨(min_le_min ha.1 hb.1).trans h.1, h.2.trans (max_le_max ha.2 hb.2)⟩

private theorem endpoint_mul (a b : ℤ) :
    endpoint a * endpoint b = ((a * b : ℤ) : ℝ) / (scale : ℝ) ^ 2 := by
  rw [endpoint, endpoint, Int.cast_mul, div_mul_div_comm, pow_two]

private theorem cast_min (a b : ℤ) : ((min a b : ℤ) : ℝ) = min (a : ℝ) (b : ℝ) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (show (a : ℝ) ≤ b by exact_mod_cast h)]
  · rw [min_eq_right h, min_eq_right (show (b : ℝ) ≤ a by exact_mod_cast h)]

private theorem cast_max (a b : ℤ) : ((max a b : ℤ) : ℝ) = max (a : ℝ) (b : ℝ) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (show (a : ℝ) ≤ b by exact_mod_cast h)]
  · rw [max_eq_left h, max_eq_left (show (b : ℝ) ≤ a by exact_mod_cast h)]

theorem contains_mul {I J : DyadicInterval} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (I.mul J).Contains (x * y) := by
  have hcorners := mul_corner_bounds hx hy
  have hsq : 0 ≤ (scale : ℝ) ^ 2 := sq_nonneg _
  have hmin : ((productMin I J : ℤ) : ℝ) / (scale : ℝ) ^ 2 ≤ x * y := by
    simpa only [endpoint_mul, min_div_div_right hsq, productMin, cast_min] using hcorners.1
  have hmax : x * y ≤ ((productMax I J : ℤ) : ℝ) / (scale : ℝ) ^ 2 := by
    simpa only [endpoint_mul, max_div_div_right hsq, productMax, cast_max] using hcorners.2
  have hlo := div_le_div_of_nonneg_right (floorDiv_cast_le (productMin I J) scale scale_pos.ne')
    cast_scale_pos.le
  have hhi := div_le_div_of_nonneg_right (le_ceilDiv_cast (productMax I J) scale scale_pos.ne')
    cast_scale_pos.le
  rw [div_div, ← pow_two] at hlo hhi
  exact ⟨hlo.trans hmin, hmax.trans hhi⟩

theorem pos_of_contains_of_lo_pos {I : DyadicInterval} {x : ℝ}
    (hx : I.Contains x) (h : 0 < I.lo) : 0 < x := by
  exact (div_pos (by exact_mod_cast h) cast_scale_pos).trans_le hx.1

theorem neg_of_contains_of_hi_neg {I : DyadicInterval} {x : ℝ}
    (hx : I.Contains x) (h : I.hi < 0) : x < 0 := by
  exact hx.2.trans_lt (div_neg_of_neg_of_pos (by exact_mod_cast h) cast_scale_pos)

theorem ne_zero_of_contains_of_sign {I : DyadicInterval} {x : ℝ} (hx : I.Contains x)
    (h : 0 < I.lo ∨ I.hi < 0) : x ≠ 0 :=
  h.elim (fun hl => (pos_of_contains_of_lo_pos hx hl).ne')
    (fun hh => (neg_of_contains_of_hi_neg hx hh).ne)

private theorem endpoint_inv_eq (a : ℤ) (ha : a ≠ 0) :
    (((scale ^ 2 : ℤ) : ℝ) / (a : ℝ)) / (scale : ℝ) = (endpoint a)⁻¹ := by
  have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  rw [endpoint, inv_div, Int.cast_pow]
  field_simp [haR, cast_scale_pos.ne']

theorem contains_inv {I : DyadicInterval} {x : ℝ}
    (hx : I.Contains x) (hs : 0 < I.lo ∨ I.hi < 0) : I.inv.Contains x⁻¹ := by
  have hbounds : (endpoint I.hi)⁻¹ ≤ x⁻¹ ∧ x⁻¹ ≤ (endpoint I.lo)⁻¹ := by
    rcases hs with hl | hh
    · have hpos : 0 < endpoint I.lo := div_pos (by exact_mod_cast hl) cast_scale_pos
      exact ⟨by simpa only [one_div] using one_div_le_one_div_of_le (hpos.trans_le hx.1) hx.2,
        by simpa only [one_div] using one_div_le_one_div_of_le hpos hx.1⟩
    · have hneg : endpoint I.hi < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hh) cast_scale_pos
      exact ⟨by simpa only [one_div] using one_div_le_one_div_of_neg_of_le hneg hx.2,
        by simpa only [one_div] using one_div_le_one_div_of_neg_of_le (hx.2.trans_lt hneg) hx.1⟩
  have hlo : I.lo ≠ 0 := by
    intro h
    rcases hs with hl | hh
    · omega
    · have hn : endpoint I.hi < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hh) cast_scale_pos
      have hp := hx.1.trans_lt (hx.2.trans_lt hn)
      simp [endpoint, h] at hp
  have hhi : I.hi ≠ 0 := by
    intro h
    rcases hs with hl | hh
    · have hp : 0 < endpoint I.lo := div_pos (by exact_mod_cast hl) cast_scale_pos
      have hn := (hp.trans_le hx.1).trans_le hx.2
      simp [endpoint, h] at hn
    · omega
  constructor
  · exact ((div_le_div_of_nonneg_right (floorDiv_cast_le (scale ^ 2) I.hi hhi)
      cast_scale_pos.le).trans_eq (endpoint_inv_eq _ hhi)).trans hbounds.1
  · exact hbounds.2.trans ((endpoint_inv_eq _ hlo).symm.trans_le
      (div_le_div_of_nonneg_right (le_ceilDiv_cast (scale ^ 2) I.lo hlo) cast_scale_pos.le))

end DyadicInterval

/-- A complex interval is an independent dyadic enclosure of each
Cartesian component. -/
structure DyadicComplexRect where
  re : DyadicInterval
  im : DyadicInterval
  deriving DecidableEq, BEq, Inhabited, Repr

namespace DyadicComplexRect

def Contains (I : DyadicComplexRect) (z : ℂ) : Prop := I.re.Contains z.re ∧ I.im.Contains z.im

def ofInts (a b : ℤ) : DyadicComplexRect :=
  ⟨DyadicInterval.ofInt a, DyadicInterval.ofInt b⟩

def add (I J : DyadicComplexRect) : DyadicComplexRect := ⟨I.re.add J.re, I.im.add J.im⟩

def sub (I J : DyadicComplexRect) : DyadicComplexRect := ⟨I.re.sub J.re, I.im.sub J.im⟩

def conj (I : DyadicComplexRect) : DyadicComplexRect := ⟨I.re, I.im.neg⟩

def mulReal (I : DyadicComplexRect) (J : DyadicInterval) : DyadicComplexRect :=
  ⟨I.re.mul J, I.im.mul J⟩

/-- Complex multiplication rounds the four real products separately. -/
def mul (I J : DyadicComplexRect) : DyadicComplexRect :=
  ⟨(I.re.mul J.re).sub (I.im.mul J.im), (I.re.mul J.im).add (I.im.mul J.re)⟩

theorem contains_ofInts (a b : ℤ) : (ofInts a b).Contains ⟨(a : ℝ), (b : ℝ)⟩ :=
  ⟨DyadicInterval.contains_ofInt a, DyadicInterval.contains_ofInt b⟩

theorem contains_add {I J : DyadicComplexRect} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.add J).Contains (z + w) :=
  ⟨DyadicInterval.contains_add hz.1 hw.1, DyadicInterval.contains_add hz.2 hw.2⟩

theorem contains_sub {I J : DyadicComplexRect} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.sub J).Contains (z - w) :=
  ⟨DyadicInterval.contains_sub hz.1 hw.1, DyadicInterval.contains_sub hz.2 hw.2⟩

theorem contains_conj {I : DyadicComplexRect} {z : ℂ} (hz : I.Contains z) :
    I.conj.Contains (starRingEnd ℂ z) :=
  ⟨hz.1, DyadicInterval.contains_neg hz.2⟩

theorem contains_mulReal {I : DyadicComplexRect} {J : DyadicInterval} {z : ℂ} {x : ℝ}
    (hz : I.Contains z) (hx : J.Contains x) : (I.mulReal J).Contains (z * (x : ℂ)) := by
  simpa only [Contains, mulReal, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, zero_add, sub_zero] using
    And.intro (DyadicInterval.contains_mul hz.1 hx) (DyadicInterval.contains_mul hz.2 hx)

theorem contains_mul {I J : DyadicComplexRect} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.mul J).Contains (z * w) :=
  ⟨DyadicInterval.contains_sub (DyadicInterval.contains_mul hz.1 hw.1)
    (DyadicInterval.contains_mul hz.2 hw.2),
    DyadicInterval.contains_add (DyadicInterval.contains_mul hz.1 hw.2)
      (DyadicInterval.contains_mul hz.2 hw.1)⟩

/-- The outward-rounded update of one lower-triangular entry. -/
def schurUpdate (Z A B : DyadicComplexRect) (pivot : DyadicInterval) : DyadicComplexRect :=
  Z.sub ((A.mulReal pivot.inv).mul B.conj)

theorem contains_schurUpdate {Z A B : DyadicComplexRect} {pivot : DyadicInterval}
    {z a b : ℂ} {d : ℝ} (hz : Z.Contains z) (ha : A.Contains a) (hb : B.Contains b)
    (hd : pivot.Contains d) (hs : 0 < pivot.lo ∨ pivot.hi < 0) :
    (schurUpdate Z A B pivot).Contains (z - (a / (d : ℂ)) * (starRingEnd ℂ b)) := by
  simpa only [schurUpdate, Complex.ofReal_inv, div_eq_mul_inv] using
    contains_sub hz (contains_mul (contains_mulReal ha (DyadicInterval.contains_inv hd hs))
      (contains_conj hb))

end DyadicComplexRect

end PeriodicAcoustic.Class52
