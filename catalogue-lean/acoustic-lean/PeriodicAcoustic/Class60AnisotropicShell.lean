import PeriodicAcoustic.Class60StationaryRows

/-! Two independent incident hops force a bounded energy on a fixed
anisotropic transverse shell. -/

noncomputable section

open scoped BigOperators

namespace PeriodicAcoustic.Class60

abbrev TransverseLattice := Fin 2 → ℤ

def transverseDet (q r : TransverseLattice) : ℤ := q 0 * r 1 - q 1 * r 0

def transverseBilinear (C : Fin 2 → Fin 2 → ℝ) (x y : Fin 2 → ℝ) : ℝ :=
  x 0 * (C 0 0 * y 0 + C 0 1 * y 1) + x 1 * (C 1 0 * y 0 + C 1 1 * y 1)

def transverseMatrixDet (C : Fin 2 → Fin 2 → ℝ) : ℝ :=
  C 0 0 * C 1 1 - C 0 1 * C 1 0

theorem transverseMatrixDet_pos (C : Fin 2 → Fin 2 → ℝ)
    (hC : ∀ i j, C i j = C j i)
    (hpos : ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < transverseBilinear C x x) :
    0 < transverseMatrixDet C := by
  have he : (![1, 0] : Fin 2 → ℝ) ≠ 0 := by
    intro h
    have hz := congrFun h (0 : Fin 2)
    norm_num at hz
  have hc00 : 0 < C 0 0 := by simpa [transverseBilinear] using hpos _ he
  let x : Fin 2 → ℝ := ![-C 0 1, C 0 0]
  have hx : x ≠ 0 := by
    intro h
    have hz := congrFun h (1 : Fin 2)
    exact hc00.ne' (by simpa [x] using hz)
  have hmul : transverseBilinear C x x = C 0 0 * transverseMatrixDet C := by
    simp only [transverseBilinear, transverseMatrixDet, x, Matrix.cons_val_zero,
      Matrix.cons_val_one, hC 1 0]
    ring
  have hh := hpos x hx
  rw [hmul] at hh
  exact (mul_pos_iff_of_pos_left hc00).mp hh

theorem stationaryTransverseEnergy_eq_bilinear (C : Fin 2 → Fin 2 → ℝ)
    (β : Fin 2 → ℝ) (m : TransverseLattice) :
    stationaryTransverseEnergy C β m = transverseBilinear C
      (stationaryTransverseMomentum β m) (stationaryTransverseMomentum β m) := by
  simp only [stationaryTransverseEnergy, transverseBilinear, Fin.sum_univ_two]
  ring

def transverseDualShift (C : Fin 2 → Fin 2 → ℝ) (q : TransverseLattice) (i : Fin 2) : ℝ :=
  C i 0 * (q 0 : ℝ) + C i 1 * (q 1 : ℝ)

def transverseShiftProjection (C : Fin 2 → Fin 2 → ℝ) (β : Fin 2 → ℝ)
    (m q : TransverseLattice) : ℝ :=
  transverseDualShift C q 0 * stationaryTransverseMomentum β m 0 +
    transverseDualShift C q 1 * stationaryTransverseMomentum β m 1

private theorem transverseDualShift_det (C : Fin 2 → Fin 2 → ℝ) (q r : TransverseLattice) :
    transverseDualShift C q 0 * transverseDualShift C r 1 -
      transverseDualShift C q 1 * transverseDualShift C r 0 =
      transverseMatrixDet C * (transverseDet q r : ℝ) := by
  simp only [transverseDualShift, transverseMatrixDet, transverseDet, Int.cast_sub, Int.cast_mul]
  ring

theorem stationaryTransverseEnergy_add_shift (C : Fin 2 → Fin 2 → ℝ)
    (hC : ∀ i j, C i j = C j i) (β : Fin 2 → ℝ) (m q : TransverseLattice) :
    stationaryTransverseEnergy C β (m + q) - stationaryTransverseEnergy C β m =
      2 * transverseShiftProjection C β m q + stationaryTransverseEnergy C 0 q := by
  simp only [stationaryTransverseEnergy_eq_bilinear, transverseBilinear, transverseShiftProjection,
    transverseDualShift, stationaryTransverseMomentum, Pi.add_apply, Int.cast_add, Pi.zero_apply,
    add_zero, hC 1 0]
  ring

def anisotropicShell (C : Fin 2 → Fin 2 → ℝ) (β : Fin 2 → ℝ) (e L : ℝ)
    (m : TransverseLattice) : Prop :=
  |stationaryTransverseEnergy C β m - e| ≤ L

def anisotropicStripWidth (C : Fin 2 → Fin 2 → ℝ) (L : ℝ) (q : TransverseLattice) : ℝ :=
  L + |stationaryTransverseEnergy C 0 q| / 2

theorem anisotropicShell_shiftProjection_le (C : Fin 2 → Fin 2 → ℝ)
    (hC : ∀ i j, C i j = C j i) (β : Fin 2 → ℝ) {e L : ℝ} {m q : TransverseLattice}
    (hm : anisotropicShell C β e L m) (hn : anisotropicShell C β e L (m + q)) :
    |transverseShiftProjection C β m q| ≤ anisotropicStripWidth C L q := by
  let x := stationaryTransverseEnergy C β m
  let y := stationaryTransverseEnergy C β (m + q)
  let z := stationaryTransverseEnergy C 0 q
  have hd : |y - x| ≤ 2 * L := by
    calc
      _ = |(y - e) - (x - e)| := by congr 1; ring
      _ ≤ |y - e| + |x - e| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (y - e) (-(x - e))
      _ ≤ _ := by linarith only [show |y - e| ≤ L from hn, show |x - e| ≤ L from hm]
  have h := stationaryTransverseEnergy_add_shift C hC β m q
  change y - x = 2 * transverseShiftProjection C β m q + z at h
  have hl : |2 * transverseShiftProjection C β m q| ≤ 2 * L + |z| := by
    rw [show 2 * transverseShiftProjection C β m q = (y - x) - z by linarith]
    exact (show |(y - x) - z| ≤ |y - x| + |z| by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (y - x) (-z)).trans (add_le_add hd le_rfl)
  rw [abs_mul, abs_of_pos (by norm_num : 0 < (2 : ℝ))] at hl
  change |transverseShiftProjection C β m q| ≤ L + |z| / 2
  linarith

private def twoStripCoordinateCap (a b c d U V : ℝ) : ℝ :=
  ((|a| + |b| + |c| + |d|) * (U + V)) / |a * d - b * c|

private theorem abs_le_twoStripCoordinateCap (a b c d U V x y : ℝ)
    (hdet : a * d - b * c ≠ 0) (hu : |a * x + b * y| ≤ U) (hv : |c * x + d * y| ≤ V) :
    |x| ≤ twoStripCoordinateCap a b c d U V ∧ |y| ≤ twoStripCoordinateCap a b c d U V := by
  let u := a * x + b * y
  let v := c * x + d * y
  let R := |a| + |b| + |c| + |d|
  have hU : 0 ≤ U := (abs_nonneg u).trans hu
  have hV : 0 ≤ V := (abs_nonneg v).trans hv
  have hlim (r s : ℝ) (hr : |r| ≤ R) (hs : |s| ≤ R) : |r * u - s * v| ≤ R * (U + V) := by
    calc
      _ ≤ |r * u| + |s * v| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (r * u) (-(s * v))
      _ ≤ R * U + R * V := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul hr hu (abs_nonneg _) ((abs_nonneg _).trans hr))
          (mul_le_mul hs hv (abs_nonneg _) ((abs_nonneg _).trans hs))
      _ = _ := by ring
  have hR_a : |a| ≤ R := by dsimp [R]; linarith only [abs_nonneg b, abs_nonneg c, abs_nonneg d]
  have hR_b : |b| ≤ R := by dsimp [R]; linarith only [abs_nonneg a, abs_nonneg c, abs_nonneg d]
  have hR_c : |c| ≤ R := by dsimp [R]; linarith only [abs_nonneg a, abs_nonneg b, abs_nonneg d]
  have hR_d : |d| ≤ R := by dsimp [R]; linarith only [abs_nonneg a, abs_nonneg b, abs_nonneg c]
  constructor
  · apply (le_div_iff₀ (abs_pos.mpr hdet)).mpr
    rw [← abs_mul, show x * (a * d - b * c) = d * u - b * v by dsimp only [u, v]; ring]
    exact hlim d b hR_d hR_b
  · apply (le_div_iff₀ (abs_pos.mpr hdet)).mpr
    rw [← abs_mul, show y * (a * d - b * c) = -(c * u - a * v) by dsimp only [u, v]; ring, abs_neg]
    exact hlim c a hR_c hR_a

def anisotropicTwoStripEnergyCap (C : Fin 2 → Fin 2 → ℝ) (L : ℝ) (q r : TransverseLattice) : ℝ :=
  let a := transverseDualShift C q 0
  let b := transverseDualShift C q 1
  let c := transverseDualShift C r 0
  let d := transverseDualShift C r 1
  let K := twoStripCoordinateCap a b c d (anisotropicStripWidth C L q) (anisotropicStripWidth C L r)
  (∑ i, ∑ j, |C i j|) * K ^ 2

theorem anisotropicTwoStripEnergyCap_nonneg (C : Fin 2 → Fin 2 → ℝ) (L : ℝ)
    (q r : TransverseLattice) : 0 ≤ anisotropicTwoStripEnergyCap C L q r := by
  unfold anisotropicTwoStripEnergyCap
  positivity

theorem anisotropicShell_energy_le_of_independent_hops (C : Fin 2 → Fin 2 → ℝ)
    (hC : ∀ i j, C i j = C j i)
    (hpos : ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < transverseBilinear C x x)
    (β : Fin 2 → ℝ) {e L : ℝ} {m q r : TransverseLattice}
    (hq : transverseDet q r ≠ 0) (hm : anisotropicShell C β e L m)
    (hmq : anisotropicShell C β e L (m + q)) (hmr : anisotropicShell C β e L (m + r)) :
    stationaryTransverseEnergy C β m ≤ anisotropicTwoStripEnergyCap C L q r := by
  let a := transverseDualShift C q 0
  let b := transverseDualShift C q 1
  let c := transverseDualShift C r 0
  let d := transverseDualShift C r 1
  let K := twoStripCoordinateCap a b c d (anisotropicStripWidth C L q) (anisotropicStripWidth C L r)
  let x := stationaryTransverseMomentum β m
  have hd : a * d - b * c ≠ 0 := by
    change transverseDualShift C q 0 * transverseDualShift C r 1 -
      transverseDualShift C q 1 * transverseDualShift C r 0 ≠ 0
    rw [transverseDualShift_det]
    exact mul_ne_zero (transverseMatrixDet_pos C hC hpos).ne' (by exact_mod_cast hq)
  have ⟨h0, h1⟩ := abs_le_twoStripCoordinateCap a b c d _ _ (x 0) (x 1) hd
    (anisotropicShell_shiftProjection_le C hC β hm hmq)
    (anisotropicShell_shiftProjection_le C hC β hm hmr)
  have hn : 0 ≤ K := (abs_nonneg (x 0)).trans h0
  have hx (i : Fin 2) : |x i| ≤ K := by
    fin_cases i
    · exact h0
    · exact h1
  unfold stationaryTransverseEnergy
  change (∑ i, ∑ j, x i * C i j * x j) ≤ (∑ i, ∑ j, |C i j|) * K ^ 2
  simp only [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  calc
    _ ≤ |x i * C i j * x j| := le_abs_self _
    _ ≤ (K * |C i j|) * K := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (hx i) (abs_nonneg _)) (hx j)
        (abs_nonneg _) (mul_nonneg hn (abs_nonneg _))
    _ = _ := by ring

end PeriodicAcoustic.Class60
