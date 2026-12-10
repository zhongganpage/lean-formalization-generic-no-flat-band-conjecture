import PeriodicAcoustic.Class66MatchedSignedHeight
import PeriodicAcoustic.Class36SliceEnvelope
import PeriodicAcoustic.Class37SmoothOuterCross

/-! Uniform axial lag estimates for the divided signed form after
the real axial mass has been matched. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class66

open Class60

def matchedLagWeight (c θ₀ : ℝ) (j : ℤ) : ℝ :=
  2 + |(j : ℝ)|/c + (|(j : ℝ)|^2+θ₀^2)/(θ₀*c)

theorem matchedLagWeight_nonneg {c θ₀ : ℝ} (hc : 0 < c) (hθ₀ : 0 < θ₀) (j : ℤ) :
    0 ≤ matchedLagWeight c θ₀ j := by
  unfold matchedLagWeight
  positivity

private theorem min_abs_le_geometric (p q : ℝ) :
    min |p| |q| ≤ Real.sqrt |p| * Real.sqrt |q| := by
  have h := mul_le_mul (Real.sqrt_le_sqrt (min_le_left |p| |q|))
    (Real.sqrt_le_sqrt (min_le_right |p| |q|)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rwa [Real.mul_self_sqrt (le_min (abs_nonneg p) (abs_nonneg q))] at h

private theorem abs_add_le_geometric_lag (p q c : ℝ) (hc : 0 < c)
    (hp : c ≤ |p|) (hq : c ≤ |q|) :
    |p+q| ≤ (2+|p-q|/c) * (Real.sqrt |p| * Real.sqrt |q|) := by
  let P := Real.sqrt |p| * Real.sqrt |q|
  have hMin : min |p| |q| ≤ P := min_abs_le_geometric p q
  have hP : c ≤ P := (le_min hp hq).trans hMin
  have hSum : |p| + |q| = 2 * min |p| |q| + abs (|p| - |q|) := by
    rcases le_total |p| |q| with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  calc
    _ ≤ |p|+|q| := abs_add_le _ _
    _ = _ := hSum
    _ ≤ 2*P+|p-q| := add_le_add (mul_le_mul_of_nonneg_left hMin (by norm_num))
      (abs_abs_sub_abs_le_abs_sub _ _)
    _ ≤ (2+|p-q|/c)*P := by
      rw [add_mul]
      apply add_le_add le_rfl
      calc
        _ = (|p-q|/c)*c := (div_mul_cancel₀ _ hc.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hP (div_nonneg (abs_nonneg _) hc.le)

private theorem abs_mul_sub_square_le_of_opposing {p q : ℝ}
    (h : (0 ≤ p ∧ q < 0) ∨ (p < 0 ∧ 0 ≤ q)) (θ₀ : ℝ) :
    |p*q-θ₀^2| ≤ |p-q|^2+θ₀^2 := by
  have hpq : |p| ≤ |p-q| ∧ |q| ≤ |p-q| := by
    rcases h with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · rw [abs_of_nonneg hp, abs_of_neg hq, abs_of_nonneg (by linarith : 0 ≤ p-q)]
      exact ⟨by linarith, by linarith⟩
    · rw [abs_of_neg hp, abs_of_nonneg hq, abs_of_nonpos (by linarith : p-q ≤ 0)]
      exact ⟨by linarith, by linarith⟩
  calc
    _ ≤ |p*q|+|θ₀^2| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg θ₀), pow_two |p-q|]
      exact add_le_add (mul_le_mul hpq.1 hpq.2 (abs_nonneg _) (abs_nonneg _)) le_rfl

/-- The bound is uniform in the increasing height. Its first moment
controls same signs and its second moment controls opposite signs. -/
theorem norm_matchedSignedFactor_le_axial_weight
    (a c θ₀ θ : ℝ) (hc : 0 < c) (hθ₀ : 0 < θ₀) (hθ : θ₀ ≤ θ)
    (n m : ℤ) (hn : c ≤ |axialMomentum a n|) (hm : c ≤ |axialMomentum a m|) :
    ‖matchedSignedFactor (axialMomentumSign a n) (axialMomentumSign a m)
      (axialMomentum a n) (axialMomentum a m) θ₀ θ‖ ≤
      matchedLagWeight c θ₀ (n-m) *
        (Real.sqrt |axialMomentum a n| * Real.sqrt |axialMomentum a m|) := by
  let p := axialMomentum a n
  let q := axialMomentum a m
  let P := Real.sqrt |p| * Real.sqrt |q|
  have hP : c ≤ P := (le_min hn hm).trans (min_abs_le_geometric p q)
  have hP₀ : 0 ≤ P := hc.le.trans hP
  have hθpos := hθ₀.trans_le hθ
  have hLag : |((n-m : ℤ) : ℝ)| = |p-q| := by
    apply congrArg abs
    simp only [p, q, axialMomentum, Int.cast_sub]
    ring
  let s := axialMomentumSign a n
  let t := axialMomentumSign a m
  change ‖matchedSignedFactor s t p q θ₀ θ‖ ≤ matchedLagWeight c θ₀ (n-m) * P
  rw [matchedLagWeight, hLag]
  by_cases hSame : s = t
  · have hs : |s| = 1 := by unfold s axialMomentumSign; split <;> norm_num
    have hf : matchedSignedFactor s t p q θ₀ θ = ((s*(p+q) : ℝ) : ℂ) := by
      rw [← hSame, matchedSignedFactor_eq s s p q θ₀ θ hθpos.ne']
      push_cast
      ring
    rw [hf, Complex.norm_real, Real.norm_eq_abs, abs_mul, hs, one_mul]
    have hCost : 0 ≤ (|p-q|^2+θ₀^2)/(θ₀*c) := by positivity
    have hNext : (2+|p-q|/c)*P ≤ (2+|p-q|/c+(|p-q|^2+θ₀^2)/(θ₀*c))*P :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCost) hP₀
    exact (abs_add_le_geometric_lag p q c hc hn hm).trans hNext
  · have hpq : (0 ≤ p ∧ q < 0) ∨ (p < 0 ∧ 0 ≤ q) := by
      by_cases hp : 0 ≤ p <;> by_cases hq : 0 ≤ q
      · exfalso; apply hSame; simp [s, t, axialMomentumSign, ← show p = axialMomentum a n from rfl,
          ← show q = axialMomentum a m from rfl, hp, hq]
      · exact Or.inl ⟨hp, lt_of_not_ge hq⟩
      · exact Or.inr ⟨lt_of_not_ge hp, hq⟩
      · exfalso; apply hSame; simp [s, t, axialMomentumSign, ← show p = axialMomentum a n from rfl,
          ← show q = axialMomentum a m from rfl, hp, hq]
    have hSigns : s+t = 0 ∧ |(t-s)/2| = 1 := by
      rcases hpq with ⟨hp, hq⟩ | ⟨hp, hq⟩
      · norm_num [s, t, axialMomentumSign, ← show p = axialMomentum a n from rfl,
          ← show q = axialMomentum a m from rfl, hp, hq.not_ge]
      · norm_num [s, t, axialMomentumSign, ← show p = axialMomentum a n from rfl,
          ← show q = axialMomentum a m from rfl, hp.not_ge, hq]
    rw [matchedSignedFactor_eq s t p q θ₀ θ hθpos.ne', hSigns.1,
      zero_div, zero_mul, Complex.ofReal_zero, zero_add, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, hSigns.2, one_mul, abs_of_pos hθpos]
    calc
      _ ≤ (|p-q|^2+θ₀^2)/θ₀ :=
        (div_le_div_of_nonneg_right (abs_mul_sub_square_le_of_opposing hpq θ₀) hθpos.le).trans
          (div_le_div_of_nonneg_left (by positivity) hθ₀ hθ)
      _ = ((|p-q|^2+θ₀^2)/(θ₀*c))*c := by field_simp [hc.ne', hθ₀.ne']
      _ ≤ ((|p-q|^2+θ₀^2)/(θ₀*c))*P := mul_le_mul_of_nonneg_left hP (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hP₀

/-- A noninteger normalized phase has a strictly positive uniform gap
in the absolute real axial momentum. -/
theorem exists_axialMomentum_abs_floor (a : ℝ) (ha : ∀ k : ℤ, a ≠ (k : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℤ, c ≤ |axialMomentum a n| := by
  let k : ℤ := ⌊a⌋
  let x := a-(k : ℝ)
  have hx : 0 < x := by
    have hk : (k : ℝ) ≤ a := Int.floor_le a
    exact sub_pos.mpr (lt_of_le_of_ne hk (Ne.symm (ha k)))
  have hx₁ : x < 1 := by
    change a-(⌊a⌋ : ℤ) < 1
    linarith only [Int.lt_floor_add_one a]
  refine ⟨min x (1-x), lt_min hx (sub_pos.mpr hx₁), ?_⟩
  intro n
  have he : axialMomentum a n = ((n+k : ℤ) : ℝ)+x := by
    simp only [axialMomentum, Int.cast_add, x]
    ring
  rw [he]
  by_cases h : 0 ≤ n+k
  · have hR : 0 ≤ ((n+k : ℤ) : ℝ) := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]
    exact (min_le_left _ _).trans (by linarith)
  · have hn : n+k ≤ -1 := by omega
    have hR : ((n+k : ℤ) : ℝ) ≤ -1 := by exact_mod_cast hn
    rw [abs_of_nonpos (by linarith)]
    exact (min_le_right _ _).trans (by linarith)

/-- The exact finite signed perturbation of an axial matrix pairing. -/
def matchedSignedAxialPairing (a θ₀ θ : ℝ) (J : Finset ℤ) (B : ℤ → ℤ → ℂ) : ℝ :=
  ∑ n ∈ J, ∑ m ∈ J,
    (matchedSignedFactor (axialMomentumSign a n) (axialMomentumSign a m)
      (axialMomentum a n) (axialMomentum a m) θ₀ θ * B n m).re

/-- A summable axial lag envelope gives form control by the absolute
real momentum, uniformly in the number of rows and the larger height. -/
theorem abs_matchedSignedAxialPairing_le (a c θ₀ θ : ℝ)
    (hc : 0 < c) (hθ₀ : 0 < θ₀) (hθ : θ₀ ≤ θ)
    (hFloor : ∀ n : ℤ, c ≤ |axialMomentum a n|)
    (J : Finset ℤ) (B : ℤ → ℤ → ℂ) (z e : ℤ → ℝ)
    (he : ∀ n, 0 ≤ e n)
    (hSummable : Summable fun j => matchedLagWeight c θ₀ j * e j)
    (hB : ∀ n m, ‖B n m‖ ≤ e (n-m) * z n * z m) :
    |matchedSignedAxialPairing a θ₀ θ J B| ≤
      (∑' j, matchedLagWeight c θ₀ j * e j) *
        ∑ n ∈ J, |axialMomentum a n| * z n ^ 2 := by
  let x (n : ℤ) := Real.sqrt |axialMomentum a n| * z n
  let w (j : ℤ) := matchedLagWeight c θ₀ j * e j
  have hw (j : ℤ) : 0 ≤ w j := mul_nonneg (matchedLagWeight_nonneg hc hθ₀ j) (he j)
  have hRows (n m : ℤ) :
      |(matchedSignedFactor (axialMomentumSign a n) (axialMomentumSign a m)
        (axialMomentum a n) (axialMomentum a m) θ₀ θ * B n m).re| ≤ w (n-m)*x n*x m := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    calc
      _ ≤ (matchedLagWeight c θ₀ (n-m) *
          (Real.sqrt |axialMomentum a n| * Real.sqrt |axialMomentum a m|)) *
            (e (n-m)*z n*z m) :=
        mul_le_mul (norm_matchedSignedFactor_le_axial_weight a c θ₀ θ hc hθ₀ hθ n m
          (hFloor n) (hFloor m)) (hB n m) (norm_nonneg _)
          (mul_nonneg (matchedLagWeight_nonneg hc hθ₀ _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
      _ = _ := by dsimp only [w,x]; ring
  have hSquare (n : ℤ) : x n ^ 2 = |axialMomentum a n| * z n ^ 2 := by
    dsimp only [x]
    rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
  unfold matchedSignedAxialPairing
  calc
    _ ≤ ∑ n ∈ J, |∑ m ∈ J, (matchedSignedFactor (axialMomentumSign a n)
          (axialMomentumSign a m) (axialMomentum a n) (axialMomentum a m) θ₀ θ * B n m).re| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ J, ∑ m ∈ J, |(matchedSignedFactor (axialMomentumSign a n)
          (axialMomentumSign a m) (axialMomentum a n) (axialMomentum a m) θ₀ θ * B n m).re| :=
      Finset.sum_le_sum fun n _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ J, ∑ m ∈ J, w (n-m)*x n*x m :=
      Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun m _ => hRows n m
    _ ≤ (∑' j, w j)*((∑ n ∈ J, x n ^ 2)+(∑ n ∈ J, x n ^ 2))/2 :=
      Class37.finite_axial_lag_pairing_le J J w x x hw hSummable
    _ = _ := by simp only [hSquare,w]; ring

/-- The preceding form estimate applies to the actual physical axial
projections of a continuous multiplier, with the transverse directions
left untruncated. -/
theorem abs_matchedSignedAxialPairing_physical_le (a c θ₀ θ : ℝ)
    (hc : 0 < c) (hθ₀ : 0 < θ₀) (hθ : θ₀ ≤ θ)
    (hFloor : ∀ n : ℤ, c ≤ |axialMomentum a n|)
    (J : Finset ℤ) (d : Cell → ℝ) (hd : Continuous d) (f : CellL2)
    (hSummable : Summable fun j => matchedLagWeight c θ₀ j * Class37.axialSliceEnvelope d hd j) :
    |matchedSignedAxialPairing a θ₀ θ J
      (fun n m => inner ℂ (axialL2Projection n f) (Class43.axialProfileMultiplier d hd
        (axialL2Projection m f)))| ≤
      (∑' j, matchedLagWeight c θ₀ j * Class37.axialSliceEnvelope d hd j) *
        ∑ n ∈ J, |axialMomentum a n| * ‖axialL2Projection n f‖^2 := by
  apply abs_matchedSignedAxialPairing_le a c θ₀ θ hc hθ₀ hθ hFloor J _
    (fun n => ‖axialL2Projection n f‖) (Class37.axialSliceEnvelope d hd)
    (Class37.axialSliceEnvelope_nonneg d hd) hSummable
  intro n m
  exact Class37.axialProfileMultiplier_inner_le_axialSliceSup d hd
    (by simpa only [one_smul] using Class37.smul_axialL2Projection_support f n (1 : ℂ))
    (by simpa only [one_smul] using Class37.smul_axialL2Projection_support f m (1 : ℂ))

end PeriodicAcoustic.Class66
