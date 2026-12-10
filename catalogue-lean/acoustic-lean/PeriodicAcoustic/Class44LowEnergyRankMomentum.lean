import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Geometry of the Class 44 small-denominator interval below the
quadratic energy threshold. -/

namespace PeriodicAcoustic.Class44

/-- A common low-energy cutoff keeps each dangerous interval away from
zero and controls variation of the multiplication coefficient `q²B`
from the centre of that interval. -/
theorem exists_lowEnergy_widenedDangerousWindow_bounds
    {A L D wmin W Bmax : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hwmin : 0 < wmin) (hW : 0 ≤ W) (hBmax : 0 ≤ Bmax) :
    ∃ C ≥ 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ E w : ℝ,
      E ≤ A*(N:ℝ)^2 → wmin*N ≤ |w| → |w| ≤ W*N →
      let J := {q : ℝ | |q+w/2| ≤ (D*(N:ℝ)^(1/5:ℝ))*Real.sqrt (E+L+1)/N}
      (∀ q ∈ J, ∀ r ∈ J, 0 ≤ q*r) ∧
        (∀ q ∈ J, wmin*N/4 ≤ |q|) ∧
        (∀ q ∈ J, |q^2-(-w/2)^2| * Bmax ≤ C*((N:ℝ)^(2/3:ℝ))^2) := by
  let U := D*Real.sqrt (A+L+1)
  let C := U*(U+W)*Bmax
  have hU0 : 0 ≤ U := by dsimp only [U]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  let T := max (1:ℝ) (4*U/wmin)
  have hT1 : 1 ≤ T := le_max_left _ _
  have hT0 : 0 ≤ T := zero_le_one.trans hT1
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt (T^3)
  have hN₀₁ : (1:ℝ) ≤ N₀ := (one_le_pow₀ hT1).trans hN₀.le
  refine ⟨C,hC,N₀,by exact_mod_cast hN₀₁,?_⟩
  intro N hN E w hE hwlo hwhi
  have hNle : (N₀:ℝ) ≤ N := by exact_mod_cast hN
  have hN1 := hN₀₁.trans hNle
  have hNpos : 0 < (N:ℝ) := zero_lt_one.trans_le hN1
  have hN2 : 1 ≤ (N:ℝ)^2 := by
    rw [pow_two]
    exact hN1.trans (le_mul_of_one_le_right hNpos.le hN1)
  let s := (N:ℝ)^(1/3:ℝ)
  have hs1 : 1 ≤ s := Real.one_le_rpow hN1 (by norm_num)
  have hs0 : 0 ≤ s := zero_le_one.trans hs1
  have hsN : s ≤ N := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1
      (show (1/3:ℝ) ≤ 1 by norm_num)
  have hs3 : s^3 = N := by
    dsimp only [s]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hNpos.le,
      show (1/3:ℝ)*(3:ℕ) = 1 by norm_num, Real.rpow_one]
  have hs2 : s^2 = (N:ℝ)^(2/3:ℝ) := by
    dsimp only [s]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hNpos.le]
    congr 1
    norm_num
  have hTs : T ≤ s := by
    have h := Real.rpow_le_rpow (pow_nonneg hT0 3) (hN₀.le.trans hNle)
      (show 0 ≤ (1/3:ℝ) by norm_num)
    rw [← Real.rpow_natCast T 3, ← Real.rpow_mul hT0,
      show (3:ℕ)*(1/3:ℝ) = 1 by norm_num, Real.rpow_one] at h
    exact h
  have hU : U*s ≤ wmin*N/4 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 4)).mpr
    have hR : 4*U ≤ wmin*s := by
      simpa only [mul_comm wmin] using (div_le_iff₀ hwmin).mp
        ((le_max_right (1:ℝ) (4*U/wmin)).trans hTs)
    have hSS : s*s ≤ N := by
      rw [← hs3]
      nlinarith only [mul_le_mul_of_nonneg_right hs1 (sq_nonneg s)]
    nlinarith only [mul_le_mul_of_nonneg_right hR hs0,
      mul_le_mul_of_nonneg_left hSS hwmin.le]
  have hUs0 : 0 ≤ U*s := mul_nonneg hU0 hs0
  have hroot : Real.sqrt (E+L+1) ≤ (N:ℝ)*Real.sqrt (A+L+1) := by
    calc
      _ ≤ Real.sqrt ((N:ℝ)^2*(A+L+1)) := by
        apply Real.sqrt_le_sqrt
        have ht := mul_le_mul_of_nonneg_left hN2 (show 0 ≤ L+1 by positivity)
        nlinarith only [hE,ht]
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg (N:ℝ)),Real.sqrt_sq hNpos.le]
  have hpow : (N:ℝ)^(1/5:ℝ) ≤ s := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hrad : (D*(N:ℝ)^(1/5:ℝ))*Real.sqrt (E+L+1)/N ≤ U*s := by
    apply (div_le_iff₀ hNpos).mpr
    calc
      _ ≤ (D*s)*((N:ℝ)*Real.sqrt (A+L+1)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow hD) hroot (Real.sqrt_nonneg _) (by positivity)
      _ = U*s*N := by dsimp only [U]; ring
  let q₀ := -w/2
  have hcentre : |q₀| = |w|/2 := by dsimp only [q₀]; rw [abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hnear (q : ℝ) (hq : |q+w/2| ≤ (D*(N:ℝ)^(1/5:ℝ))*Real.sqrt (E+L+1)/N) : |q-q₀| ≤ U*s := by
    simpa only [q₀,neg_div,sub_neg_eq_add] using hq.trans hrad
  refine ⟨?_,?_,?_⟩
  · intro q hq r hr
    have hq' := abs_le.mp (hnear q hq)
    have hr' := abs_le.mp (hnear r hr)
    by_cases hsign : 0 ≤ q₀
    · rw [abs_of_nonneg hsign] at hcentre
      exact mul_nonneg (by linarith only [hq'.1,hcentre,hwlo,hU,hUs0])
        (by linarith only [hr'.1,hcentre,hwlo,hU,hUs0])
    · rw [abs_of_nonpos (le_of_not_ge hsign)] at hcentre
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith only [hq'.2,hcentre,hwlo,hU,hUs0])
        (by linarith only [hr'.2,hcentre,hwlo,hU,hUs0])
  · intro q hq
    have hTri : |q₀| ≤ |q|+U*s := by
      calc
        _ = |q-(q-q₀)| := by rw [sub_sub_cancel]
        _ ≤ |q|+|q-q₀| := abs_sub _ _
        _ ≤ |q|+U*s := add_le_add_right (hnear q hq) _
    linarith only [hTri,hcentre,hwlo,hU]
  · intro q hq
    have hsum : |q+q₀| ≤ (U+W)*N := by
      calc
        _ = |(q-q₀)+(-w)| := by dsimp only [q₀]; congr 1; ring
        _ ≤ |q-q₀|+|w| := by simpa only [abs_neg] using abs_add_le (q-q₀) (-w)
        _ ≤ U*s+W*N := add_le_add (hnear q hq) hwhi
        _ ≤ (U+W)*N := by rw [add_mul]; exact add_le_add (mul_le_mul_of_nonneg_left hsN hU0) le_rfl
    change |q^2-q₀^2| * Bmax ≤ C*((N:ℝ)^(2/3:ℝ))^2
    rw [show q^2-q₀^2 = (q-q₀)*(q+q₀) by ring,abs_mul]
    calc
      _ ≤ (U*s*((U+W)*N))*Bmax :=
        mul_le_mul_of_nonneg_right (mul_le_mul (hnear q hq) hsum (abs_nonneg _) hUs0) hBmax
      _ = _ := by rw [← hs2, ← hs3]; dsimp only [C]; ring

end PeriodicAcoustic.Class44
