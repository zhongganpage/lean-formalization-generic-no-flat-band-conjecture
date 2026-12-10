import PeriodicAcoustic.Class63Dyadic208
import PeriodicAcoustic.Class52IntervalReplay

/-! Cartesian complex enclosure and division-first Schur updates on the
literal Class 63 grid. -/

namespace PeriodicAcoustic.Class63.Dyadic208

open Class52

noncomputable def RectContains (I : DyadicComplexRect) (z : ℂ) : Prop := Contains I.re z.re ∧ Contains I.im z.im

def encloseComplex (q : ℚ × ℚ) : DyadicComplexRect := ⟨enclose q.1,enclose q.2⟩

theorem rectContains_encloseComplex (q : ℚ × ℚ) :
    RectContains (encloseComplex q) (⟨(q.1:ℝ),(q.2:ℝ)⟩ : ℂ) :=
  ⟨contains_enclose q.1,contains_enclose q.2⟩

theorem rectContains_zeroRect : RectContains IntervalReplay.zeroRect 0 := by
  simpa only [RectContains,IntervalReplay.zeroRect,DyadicComplexRect.ofInts,DyadicInterval.ofInt,
    zero_mul,Complex.zero_re,Complex.zero_im] using And.intro contains_zero contains_zero

def mulReal (I : DyadicComplexRect) (J : DyadicInterval) : DyadicComplexRect :=
  ⟨mul I.re J,mul I.im J⟩

def mulRect (I J : DyadicComplexRect) : DyadicComplexRect :=
  ⟨(mul I.re J.re).sub (mul I.im J.im),(mul I.re J.im).add (mul I.im J.re)⟩

theorem rectContains_mulReal {I : DyadicComplexRect} {J : DyadicInterval} {z : ℂ} {x : ℝ}
    (hz : RectContains I z) (hx : Contains J x) : RectContains (mulReal I J) (z*(x:ℂ)) := by
  simpa only [RectContains,mulReal,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,zero_add,sub_zero] using And.intro (contains_mul hz.1 hx) (contains_mul hz.2 hx)

theorem rectContains_mul {I J : DyadicComplexRect} {z w : ℂ} (hz : RectContains I z) (hw : RectContains J w) :
    RectContains (mulRect I J) (z*w) :=
  ⟨contains_sub (contains_mul hz.1 hw.1) (contains_mul hz.2 hw.2),
    contains_add (contains_mul hz.1 hw.2) (contains_mul hz.2 hw.1)⟩

theorem rectContains_conj {I : DyadicComplexRect} {z : ℂ} (hz : RectContains I z) :
    RectContains I.conj (starRingEnd ℂ z) := ⟨hz.1,contains_neg hz.2⟩

theorem rectContains_sub {I J : DyadicComplexRect} {z w : ℂ} (hz : RectContains I z) (hw : RectContains J w) :
    RectContains (I.sub J) (z-w) := ⟨contains_sub hz.1 hw.1,contains_sub hz.2 hw.2⟩

def schurUpdate (I L R : DyadicComplexRect) (p : DyadicInterval) : DyadicComplexRect :=
  I.sub (mulRect (mulReal L (inv p)) R.conj)

theorem rectContains_schurUpdate {I L R : DyadicComplexRect} {p : DyadicInterval}
    {a l r : ℂ} {x : ℝ} (hI : RectContains I a) (hL : RectContains L l) (hR : RectContains R r)
    (hp : Contains p x) (hs : 0 < p.lo ∨ p.hi < 0) :
    RectContains (schurUpdate I L R p) (a-(l/(x:ℂ))*starRingEnd ℂ r) := by
  simpa only [schurUpdate,div_eq_mul_inv,Complex.ofReal_inv] using
    rectContains_sub hI (rectContains_mul (rectContains_mulReal hL (contains_inv hp hs)) (rectContains_conj hR))

theorem rectContains_realDiagonal {I : DyadicComplexRect} {z : ℂ} (hz : RectContains I z) (hi : z.im = 0) :
    RectContains (IntervalReplay.realDiagonal I) z := by
  refine ⟨hz.1,?_⟩
  rw [hi]
  simpa only [IntervalReplay.realDiagonal,DyadicInterval.ofInt,zero_mul] using contains_zero

/-- Coarsen a 208-bit tick enclosure by outward rounding. This connects
the source replay to the existing exact-pivot inertia theorem. -/
def coarsen (p : DyadicInterval) : DyadicInterval :=
  ⟨DyadicInterval.floorDiv p.lo (2^136),DyadicInterval.ceilDiv p.hi (2^136)⟩

theorem coarsen_contains {p : DyadicInterval} {x : ℝ} (h : Contains p x) :
    (coarsen p).Contains x := by
  have hs : 0 ≤ (DyadicInterval.scale:ℝ) := by exact_mod_cast DyadicInterval.scale_pos.le
  have hr : (2:ℤ)^136 ≠ 0 := by norm_num
  have he : (Int.cast ((2:ℤ)^136):ℝ)*(DyadicInterval.scale:ℝ) = (scale:ℝ) := by
    exact_mod_cast (show (2:ℤ)^136*DyadicInterval.scale = scale by decide +kernel)
  have hlo := div_le_div_of_nonneg_right (DyadicInterval.floorDiv_cast_le p.lo (2^136) hr) hs
  have hhi := div_le_div_of_nonneg_right (DyadicInterval.le_ceilDiv_cast p.hi (2^136) hr) hs
  rw [div_div,he] at hlo hhi
  exact ⟨hlo.trans h.1,h.2.trans hhi⟩

end PeriodicAcoustic.Class63.Dyadic208
