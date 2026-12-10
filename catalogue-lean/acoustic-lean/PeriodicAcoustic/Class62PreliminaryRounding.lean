import PeriodicAcoustic.Class62PreliminaryCertificate

/-! Interpretation of the exact Class 62 grids as real coefficients and
the source weighted row inequality. -/

namespace PeriodicAcoustic.Class62

theorem ceilSqrt_eq_natCeil_sqrt (n : ℕ) : ceilSqrt n = ⌈Real.sqrt (n : ℝ)⌉₊ := by
  apply le_antisymm
  · apply ceilSqrt_le_iff.mpr
    have hs := Nat.le_ceil (Real.sqrt (n : ℝ))
    have h := (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mpr hs
    rw [Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ))] at h
    exact_mod_cast h
  · apply Nat.ceil_le.mpr
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ))]
    exact_mod_cast le_ceilSqrt_sq n

/-- The integer square root computes the actual least upward force grid
rounding, including the exact-square case. -/
theorem forceEntryMillion_eq_ceil_source (n m q : ℤ) :
    forceEntryMillion n m q =
      ⌈(1000000 : ℝ) * ((axialVerticalCoefficientMilli (n-m) q : ℝ)/1000) *
        Real.sqrt ((((n : ℝ)+1/2)^2+49/100) * (((m : ℝ)+1/2)^2+49/100))⌉₊ := by
  unfold forceEntryMillion
  rw [ceilSqrt_eq_natCeil_sqrt]
  congr 1
  rw [← halfShiftModulusSq100_cast n, ← halfShiftModulusSq100_cast m]
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  push_cast
  ring

theorem roundUpQuotient_eq_intCeil (p q : ℕ) (hq : 0 < q) :
    (roundUpQuotient p q : ℤ) = ⌈(p : ℝ)/(q : ℝ)⌉ := by
  symm
  apply Int.ceil_eq_iff.mpr
  push_cast
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  constructor
  · rw [lt_div_iff₀ hqR]
    have hdiv : (↑(p%q) : ℝ)+(q : ℝ)*(↑(p/q) : ℝ) = p := by
      exact_mod_cast Nat.mod_add_div p q
    by_cases hz : p%q = 0
    · simp only [hz, Nat.cast_zero, zero_add] at hdiv
      simp [roundUpQuotient, hz]
      nlinarith only [hdiv, hqR]
    · have hr : 0 < (↑(p%q) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
      simp [roundUpQuotient, hz]
      nlinarith only [hdiv, hr]
  · apply (div_le_iff₀ hqR).mpr
    have h : (p : ℝ) ≤ (q : ℝ) * roundUpQuotient p q := by
      exact_mod_cast le_mul_roundUpQuotient p q hq
    exact h.trans_eq (mul_comm _ _)

/-- One rounded low-strip placement bounds its unrounded real value. -/
theorem lowStripPlacement_dominates (g : DetuningGrid) (n r : ℤ) (x y : ℕ)
    (hr : 0 < g.gap r) (hr' : 0 < g.gap (r-1)) :
    ((centerCrossingMilli n : ℝ)/1000) * ((x : ℝ)/1000000) * ((y : ℝ)/1000000) /
      ((g.gap r : ℝ) * (g.gap (r-1) : ℝ)) ≤ (lowStripPlacement g n r x y : ℝ)/100000000 := by
  have hd : 0 < 10000000*g.gap r*g.gap (r-1) := by positivity
  have hr₁ : 0 < (g.gap r : ℝ) := by exact_mod_cast hr
  have hr₂ : 0 < (g.gap (r-1) : ℝ) := by exact_mod_cast hr'
  have hmul := le_mul_roundUpQuotient (centerCrossingMilli n*x*y)
    (10000000*g.gap r*g.gap (r-1)) hd
  have h : (centerCrossingMilli n : ℝ)*x*y /
        (10000000*(g.gap r : ℝ)*(g.gap (r-1) : ℝ)) ≤ lowStripPlacement g n r x y := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hReal : (centerCrossingMilli n : ℝ)*x*y ≤
        (10000000*(g.gap r : ℝ)*(g.gap (r-1) : ℝ))*(lowStripPlacement g n r x y : ℝ) := by
      exact_mod_cast hmul
    exact hReal.trans_eq (mul_comm _ _)
  calc
    _ = ((centerCrossingMilli n : ℝ)*x*y /
        (10000000*(g.gap r : ℝ)*(g.gap (r-1) : ℝ)))/100000000 := by
      field_simp
      ring
    _ ≤ _ := div_le_div_of_nonneg_right h (by norm_num)

/-- One rounded exterior placement bounds its unrounded real value,
with the exact difference of consecutive vertical squares. -/
theorem exteriorPlacement_dominates (n r : ℤ) (x : ℕ) :
    ((centerCrossingMilli n : ℝ)/1000) * ((x : ℝ)/1000000) /
      |(r : ℝ)^2-((r : ℝ)-1)^2| ≤ (exteriorPlacement n r x : ℝ)/100000000 := by
  have hd : 0 < (2*r-1).natAbs := Int.natAbs_pos.mpr (by omega)
  have hdR : 0 < ((2*r-1).natAbs : ℝ) := by exact_mod_cast hd
  have hDiff : |(r : ℝ)^2-((r : ℝ)-1)^2| = ((2*r-1).natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    congr 1
    push_cast
    ring
  have hmul := le_mul_roundUpQuotient (centerCrossingMilli n*x) (10*(2*r-1).natAbs)
    (by positivity)
  have h : (centerCrossingMilli n : ℝ)*x/(10*((2*r-1).natAbs : ℝ)) ≤
      exteriorPlacement n r x := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hReal : (centerCrossingMilli n : ℝ)*x ≤
        (10*((2*r-1).natAbs : ℝ))*(exteriorPlacement n r x : ℝ) := by
      exact_mod_cast hmul
    exact hReal.trans_eq (mul_comm _ _)
  rw [hDiff]
  calc
    _ = ((centerCrossingMilli n : ℝ)*x/(10*((2*r-1).natAbs : ℝ)))/100000000 := by
      field_simp
      ring
    _ ≤ _ := div_le_div_of_nonneg_right h (by norm_num)

theorem preliminaryWitness_entry_lower {R : DetuningSparseRows} {x : Array ℕ}
    (hc : checkPreliminaryWitness R x = true) {i : ℕ} (hi : i < x.size) :
    1680514 ≤ x[i] := by
  simp only [checkPreliminaryWitness, Bool.and_eq_true] at hc
  exact of_decide_eq_true ((Array.all_eq_true.mp hc.1.2) i hi)

theorem preliminaryWitness_row_check {R : DetuningSparseRows} {x : Array ℕ}
    (hc : checkPreliminaryWitness R x = true) {i : ℕ} (hi : i < preliminaryGrid.size)
    (hr : (preliminaryGrid.row i).2.natAbs ≤ 31) :
    10*rowResponse R x i ≤ 997555*signedWeightMilli (preliminaryGrid.row i).1*x.getD i 0 := by
  simp only [checkPreliminaryWitness, Bool.and_eq_true] at hc
  have hiCheck := List.all_eq_true.mp hc.2 i (List.mem_range.mpr hi)
  simpa only [hr, ite_true, decide_eq_true_eq] using hiCheck

/-- Decoding a successful integer row check gives exactly the real
weighted row ratio used in the preliminary certificate. -/
theorem preliminaryWitness_row_bound {R : DetuningSparseRows} {x : Array ℕ}
    (hc : checkPreliminaryWitness R x = true) {i : ℕ} (hi : i < preliminaryGrid.size)
    (hr : (preliminaryGrid.row i).2.natAbs ≤ 31) :
    (rowResponse R x i : ℝ)/10000000000000000 ≤
      ((997555 : ℝ)/1000000) * ((signedWeightMilli (preliminaryGrid.row i).1 : ℝ)/1000) *
        ((x.getD i 0 : ℝ)/100000000) := by
  have h : (10 : ℝ)*rowResponse R x i ≤
      997555*(signedWeightMilli (preliminaryGrid.row i).1 : ℝ)*x.getD i 0 := by
    exact_mod_cast preliminaryWitness_row_check hc hi hr
  nlinarith only [h]

end PeriodicAcoustic.Class62

