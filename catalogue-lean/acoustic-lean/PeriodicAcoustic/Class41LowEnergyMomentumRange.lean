import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Below a quadratic energy threshold, each dangerous momentum interval
has bounded radius, fixed sign, and quadratic drift linear in the winding degree. -/

namespace PeriodicAcoustic.Class41

/-- A common low-energy cutoff keeps each dangerous interval away from
zero and controls variation of the multiplication coefficient `q²B`
from the centre of that interval. -/
theorem exists_lowEnergyDangerousWindow_bounds
    {A L D wmin W Bmax : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hwmin : 0 < wmin) (hW : 0 ≤ W) (hBmax : 0 ≤ Bmax) :
    ∃ C ≥ 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ E w : ℝ,
      E ≤ A*(N:ℝ)^2 → wmin*N ≤ |w| → |w| ≤ W*N →
      let J := {q : ℝ | |q+w/2| ≤ D*Real.sqrt (E+L+1)/N}
      (∀ q ∈ J, ∀ r ∈ J, 0 ≤ q*r) ∧
        (∀ q ∈ J, wmin*N/4 ≤ |q|) ∧
        (∀ q ∈ J, |q^2-(-w/2)^2| * Bmax ≤ C*N) := by
  let U := D*Real.sqrt (A+L+1)
  let C := U*(U+W)*Bmax
  have hU0 : 0 ≤ U := by dsimp only [U]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt (max (1:ℝ) (4*U/wmin))
  have hN₀₁ : (1:ℝ) ≤ N₀ := (le_max_left _ _).trans hN₀.le
  refine ⟨C,hC,N₀,by exact_mod_cast hN₀₁,?_⟩
  intro N hN E w hE hwlo hwhi
  have hNle : (N₀:ℝ) ≤ N := by exact_mod_cast hN
  have hN1 := hN₀₁.trans hNle
  have hNpos : 0 < (N:ℝ) := zero_lt_one.trans_le hN1
  have hN2 : 1 ≤ (N:ℝ)^2 := by
    rw [pow_two]
    exact hN1.trans (le_mul_of_one_le_right hNpos.le hN1)
  have hU : U ≤ wmin*N/4 := by
    have hR := (div_le_iff₀ hwmin).mp ((le_max_right _ _).trans (hN₀.le.trans hNle))
    linarith only [hR, mul_comm (N:ℝ) wmin]
  have hroot : Real.sqrt (E+L+1) ≤ (N:ℝ)*Real.sqrt (A+L+1) := by
    calc
      _ ≤ Real.sqrt ((N:ℝ)^2*(A+L+1)) := by
        apply Real.sqrt_le_sqrt
        have ht := mul_le_mul_of_nonneg_left hN2 (show 0 ≤ L+1 by positivity)
        nlinarith only [hE,ht]
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg (N:ℝ)),Real.sqrt_sq hNpos.le]
  have hrad : D*Real.sqrt (E+L+1)/N ≤ U := by
    apply (div_le_iff₀ hNpos).mpr
    calc
      _ ≤ D*((N:ℝ)*Real.sqrt (A+L+1)) := mul_le_mul_of_nonneg_left hroot hD
      _ = U*N := by dsimp only [U]; ring
  let q₀ := -w/2
  have hcentre : |q₀| = |w|/2 := by dsimp only [q₀]; rw [abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hnear (q : ℝ) (hq : |q+w/2| ≤ D*Real.sqrt (E+L+1)/N) : |q-q₀| ≤ U := by
    simpa only [q₀,neg_div,sub_neg_eq_add] using hq.trans hrad
  refine ⟨?_,?_,?_⟩
  · intro q hq r hr
    have hq' := abs_le.mp (hnear q hq)
    have hr' := abs_le.mp (hnear r hr)
    by_cases hsign : 0 ≤ q₀
    · rw [abs_of_nonneg hsign] at hcentre
      exact mul_nonneg (by linarith only [hq'.1,hcentre,hwlo,hU,hU0])
        (by linarith only [hr'.1,hcentre,hwlo,hU,hU0])
    · rw [abs_of_nonpos (le_of_not_ge hsign)] at hcentre
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith only [hq'.2,hcentre,hwlo,hU,hU0])
        (by linarith only [hr'.2,hcentre,hwlo,hU,hU0])
  · intro q hq
    have hTri : |q₀| ≤ |q|+U := by
      calc
        _ = |q-(q-q₀)| := by rw [sub_sub_cancel]
        _ ≤ |q|+|q-q₀| := abs_sub _ _
        _ ≤ |q|+U := add_le_add_right (hnear q hq) _
    linarith only [hTri,hcentre,hwlo,hU]
  · intro q hq
    have hsum : |q+q₀| ≤ (U+W)*N := by
      calc
        _ = |(q-q₀)+(-w)| := by dsimp only [q₀]; congr 1; ring
        _ ≤ |q-q₀|+|w| := by simpa only [abs_neg] using abs_add_le (q-q₀) (-w)
        _ ≤ U+W*N := add_le_add (hnear q hq) hwhi
        _ ≤ (U+W)*N := by rw [add_mul]; exact add_le_add_left (le_mul_of_one_le_right hU0 hN1) _
    change |q^2-q₀^2| * Bmax ≤ C*N
    rw [show q^2-q₀^2 = (q-q₀)*(q+q₀) by ring,abs_mul]
    calc
      _ ≤ (U*((U+W)*N))*Bmax :=
        mul_le_mul_of_nonneg_right (mul_le_mul (hnear q hq) hsum (abs_nonneg _) hU0) hBmax
      _ = _ := by dsimp only [C]; ring

end PeriodicAcoustic.Class41
