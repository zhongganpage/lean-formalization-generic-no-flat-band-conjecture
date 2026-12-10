import PeriodicAcoustic.Class52IntervalPanels

/-! Exact singleton enclosures for rational entries on the source lattice. -/

namespace PeriodicAcoustic.Class52.IntervalReplay

theorem encloseRat_eq_tick (q : ℚ) (t : ℤ)
    (ht : q * (DyadicInterval.scale : ℚ) = (t : ℚ)) :
    encloseRat q = ⟨t, t⟩ := by
  have hd : (0 : ℤ) < q.den := Int.natCast_pos.mpr q.den_pos
  have hdQ : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have hq : q = (q.num : ℚ) / (q.den : ℚ) := by rw [Rat.num_div_den]
  have hn : q.num * DyadicInterval.scale = t * (q.den : ℤ) := by
    rw [hq, div_mul_eq_mul_div] at ht
    have ht' := (div_eq_iff hdQ).mp ht
    exact_mod_cast ht'
  rw [encloseRat, DyadicInterval.ofFraction, hn]
  simp [DyadicInterval.floorDiv, DyadicInterval.ceilDiv, hd.not_gt, ← neg_mul,
    Int.mul_ediv_cancel _ hd.ne']

theorem encloseRat_eighth (a : ℤ) :
    encloseRat ((a : ℚ) / 8) = ⟨a * 2 ^ 69, a * 2 ^ 69⟩ := by
  apply encloseRat_eq_tick
  push_cast
  norm_num [DyadicInterval.scale]
  ring

end PeriodicAcoustic.Class52.IntervalReplay
