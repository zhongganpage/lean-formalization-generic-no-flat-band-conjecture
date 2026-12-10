import PeriodicAcoustic.Class52DyadicIntervals

/-! Outward integer-tick arithmetic at the literal Class 63 precision. -/

namespace PeriodicAcoustic.Class63.Dyadic208

open Class52 Class52.DyadicInterval

def scale : ℤ := 2^208

private theorem scale_pos : 0 < scale := by norm_num [scale]

private theorem real_scale_pos : 0 < (scale : ℝ) := by exact_mod_cast scale_pos

noncomputable def endpoint (a : ℤ) : ℝ := (a:ℝ)/(scale:ℝ)

noncomputable def Contains (I : DyadicInterval) (x : ℝ) : Prop := endpoint I.lo ≤ x ∧ x ≤ endpoint I.hi

def enclose (q : ℚ) : DyadicInterval :=
  ⟨floorDiv (q.num*scale) q.den,ceilDiv (q.num*scale) q.den⟩

theorem contains_enclose (q : ℚ) : Contains (enclose q) (q:ℝ) := by
  have hd : (q.den:ℤ) ≠ 0 := Int.natCast_ne_zero.mpr q.den_nz
  have hq : (((q.num*scale:ℤ):ℝ)/(q.den:ℝ))/(scale:ℝ) = (q:ℝ) := by
    rw [Int.cast_mul,Rat.cast_def]
    field_simp [real_scale_pos.ne',q.den_nz]
  have hlo := div_le_div_of_nonneg_right (floorDiv_cast_le (q.num*scale) (q.den:ℤ) hd) real_scale_pos.le
  have hhi := div_le_div_of_nonneg_right (le_ceilDiv_cast (q.num*scale) (q.den:ℤ) hd) real_scale_pos.le
  rw [Int.cast_natCast] at hlo hhi
  exact ⟨hlo.trans_eq hq,hq.symm.trans_le hhi⟩

theorem contains_zero : Contains ⟨0,0⟩ 0 := by simp [Contains,endpoint]

theorem contains_add {I J : DyadicInterval} {x y : ℝ} (hx : Contains I x) (hy : Contains J y) :
    Contains (I.add J) (x+y) := by
  simpa only [Contains,DyadicInterval.add,endpoint,Int.cast_add,add_div] using
    And.intro (add_le_add hx.1 hy.1) (add_le_add hx.2 hy.2)

theorem contains_sub {I J : DyadicInterval} {x y : ℝ} (hx : Contains I x) (hy : Contains J y) :
    Contains (I.sub J) (x-y) := by
  simpa only [Contains,DyadicInterval.sub,endpoint,Int.cast_sub,sub_div] using
    And.intro (sub_le_sub hx.1 hy.2) (sub_le_sub hx.2 hy.1)

theorem contains_neg {I : DyadicInterval} {x : ℝ} (hx : Contains I x) : Contains I.neg (-x) := by
  simpa only [Contains,DyadicInterval.neg,endpoint,Int.cast_neg,neg_div] using
    And.intro (neg_le_neg hx.2) (neg_le_neg hx.1)

private def twoCornerMin (I J : DyadicInterval) : ℤ :=
  min (min (I.lo*J.lo) (I.lo*J.hi)) (min (I.hi*J.lo) (I.hi*J.hi))

private def twoCornerMax (I J : DyadicInterval) : ℤ :=
  max (max (I.lo*J.lo) (I.lo*J.hi)) (max (I.hi*J.lo) (I.hi*J.hi))

def mul (I J : DyadicInterval) : DyadicInterval :=
  ⟨floorDiv (twoCornerMin I J) scale,ceilDiv (twoCornerMax I J) scale⟩

private theorem mul_between {a b x : ℝ} (t : ℝ) (hx : a ≤ x ∧ x ≤ b) :
    min (a*t) (b*t) ≤ x*t ∧ x*t ≤ max (a*t) (b*t) := by
  rcases le_total 0 t with h | h
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hx.1 h),
      (mul_le_mul_of_nonneg_right hx.2 h).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hx.2 h),
      (mul_le_mul_of_nonpos_right hx.1 h).trans (le_max_left _ _)⟩

private theorem mul_four_corner_bounds {a b c d x y : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    min (min (a*c) (a*d)) (min (b*c) (b*d)) ≤ x*y ∧
      x*y ≤ max (max (a*c) (a*d)) (max (b*c) (b*d)) := by
  have ha : min (a*c) (a*d) ≤ a*y ∧ a*y ≤ max (a*c) (a*d) := by
    simpa only [mul_comm a] using mul_between a hy
  have hb : min (b*c) (b*d) ≤ b*y ∧ b*y ≤ max (b*c) (b*d) := by
    simpa only [mul_comm b] using mul_between b hy
  have h := mul_between y hx
  exact ⟨(min_le_min ha.1 hb.1).trans h.1,h.2.trans (max_le_max ha.2 hb.2)⟩

private theorem endpoint_product (a b : ℤ) :
    endpoint a*endpoint b = ((a*b:ℤ):ℝ)/(scale:ℝ)^2 := by
  rw [endpoint,endpoint,Int.cast_mul,div_mul_div_comm,pow_two]

theorem contains_mul {I J : DyadicInterval} {x y : ℝ} (hx : Contains I x) (hy : Contains J y) :
    Contains (mul I J) (x*y) := by
  have h := mul_four_corner_bounds hx hy
  have hmin : ((twoCornerMin I J:ℤ):ℝ)/(scale:ℝ)^2 ≤ x*y := by
    simpa only [endpoint_product,min_div_div_right (sq_nonneg (scale:ℝ)),twoCornerMin,Int.cast_min] using h.1
  have hmax : x*y ≤ ((twoCornerMax I J:ℤ):ℝ)/(scale:ℝ)^2 := by
    simpa only [endpoint_product,max_div_div_right (sq_nonneg (scale:ℝ)),twoCornerMax,Int.cast_max] using h.2
  have hlo := div_le_div_of_nonneg_right (floorDiv_cast_le (twoCornerMin I J) scale scale_pos.ne') real_scale_pos.le
  have hhi := div_le_div_of_nonneg_right (le_ceilDiv_cast (twoCornerMax I J) scale scale_pos.ne') real_scale_pos.le
  rw [div_div,← pow_two] at hlo hhi
  exact ⟨hlo.trans hmin,hmax.trans hhi⟩

theorem pos_of_contains {I : DyadicInterval} {x : ℝ} (hx : Contains I x) (hi : 0 < I.lo) : 0 < x :=
  (div_pos (by exact_mod_cast hi) real_scale_pos).trans_le hx.1

theorem neg_of_contains {I : DyadicInterval} {x : ℝ} (hx : Contains I x) (hi : I.hi < 0) : x < 0 :=
  hx.2.trans_lt (div_neg_of_neg_of_pos (by exact_mod_cast hi) real_scale_pos)

def inv (I : DyadicInterval) : DyadicInterval :=
  ⟨floorDiv (scale^2) I.hi,ceilDiv (scale^2) I.lo⟩

private theorem reciprocal_endpoint (a : ℤ) (ha : a ≠ 0) :
    (((scale^2:ℤ):ℝ)/(a:ℝ))/(scale:ℝ) = (endpoint a)⁻¹ := by
  have ha' : (a:ℝ) ≠ 0 := by exact_mod_cast ha
  rw [endpoint,inv_div,Int.cast_pow]
  field_simp [ha',real_scale_pos.ne']

theorem contains_inv {I : DyadicInterval} {x : ℝ} (hx : Contains I x)
    (hs : 0 < I.lo ∨ I.hi < 0) : Contains (inv I) x⁻¹ := by
  have hb : (endpoint I.hi)⁻¹ ≤ x⁻¹ ∧ x⁻¹ ≤ (endpoint I.lo)⁻¹ := by
    rcases hs with h | h
    · have hp : 0 < endpoint I.lo := div_pos (by exact_mod_cast h) real_scale_pos
      exact ⟨by simpa only [one_div] using one_div_le_one_div_of_le (hp.trans_le hx.1) hx.2,
        by simpa only [one_div] using one_div_le_one_div_of_le hp hx.1⟩
    · have hn : endpoint I.hi < 0 := div_neg_of_neg_of_pos (by exact_mod_cast h) real_scale_pos
      exact ⟨by simpa only [one_div] using one_div_le_one_div_of_neg_of_le hn hx.2,
        by simpa only [one_div] using one_div_le_one_div_of_neg_of_le (hx.2.trans_lt hn) hx.1⟩
  have hlo : I.lo ≠ 0 := by
    intro he
    have h := hx.1
    rcases hs with hp | hn
    · omega
    · have hneg := neg_of_contains hx hn
      simp [endpoint,he] at h
      exact hneg.not_ge h
  have hhi : I.hi ≠ 0 := by
    intro he
    have h := hx.2
    rcases hs with hp | hn
    · have hpos := pos_of_contains hx hp
      simp [endpoint,he] at h
      exact hpos.not_ge h
    · omega
  constructor
  · exact ((div_le_div_of_nonneg_right (floorDiv_cast_le (scale^2) I.hi hhi) real_scale_pos.le).trans_eq
      (reciprocal_endpoint _ hhi)).trans hb.1
  · exact hb.2.trans ((reciprocal_endpoint _ hlo).symm.trans_le
      (div_le_div_of_nonneg_right (le_ceilDiv_cast (scale^2) I.lo hlo) real_scale_pos.le))

end PeriodicAcoustic.Class63.Dyadic208
