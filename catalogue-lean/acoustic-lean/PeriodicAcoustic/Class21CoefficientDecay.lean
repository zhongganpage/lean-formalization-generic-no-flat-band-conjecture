import PeriodicAcoustic.Class21AnalyticTail
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries

/-! Anisotropic exponential coefficient estimates imply the weighted
Fourier summability used by the normalized analytic comparison. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class21

theorem power_le_exp_with_margin (m : ℕ) (q s : ℝ) (hq : 0 < q) (hs : 0 ≤ s) :
    (1+s)^m ≤ ((m.factorial : ℝ) * Real.exp q / q^m) * Real.exp (q*s) := by
  have h := Real.pow_div_factorial_le_exp (x := q * (1+s)) (by positivity) m
  have hfac : 0 < (m.factorial : ℝ) := by exact_mod_cast m.factorial_pos
  have h₁ := (div_le_iff₀ hfac).mp h
  rw [mul_pow, mul_add, mul_one, Real.exp_add] at h₁
  have hEq : q^m * (((m.factorial : ℝ) * Real.exp q / q^m) * Real.exp (q*s)) =
      Real.exp q * Real.exp (q*s) * (m.factorial : ℝ) := by
    field_simp [(pow_pos hq m).ne']
  apply (mul_le_mul_iff_right₀ (pow_pos hq m)).mp
  rw [hEq]
  exact h₁

private theorem summable_exp_abs_int (q : ℝ) (hq : 0 < q) :
    Summable (fun n : ℤ => Real.exp (-(q * |(n : ℝ)|))) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have hG := summable_geometric_of_lt_one (Real.exp_nonneg (-q))
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hq))
  constructor <;>
    simpa [Int.cast_natCast, Int.cast_neg, abs_neg, abs_of_nonneg, ← Real.exp_nat_mul,
      mul_neg, mul_comm q] using hG

private def indexTriple : Index ≃ ℤ × ℤ × ℤ where
  toFun n := (n 0, n 1,n 2)
  invFun n := ![n.1,n.2.1,n.2.2]
  left_inv n := by funext i; fin_cases i <;> rfl
  right_inv n := by rcases n with ⟨a,b,c⟩; rfl

def totalShiftLength (n : Index) : ℝ := axialLength n + ∑ j : Fin 2, |(n j.succ : ℝ)|

theorem summable_exp_totalShiftLength (q : ℝ) (hq : 0 < q) :
    Summable (fun n : Index => Real.exp (-(q * totalShiftLength n))) := by
  let f (t : ℤ) := Real.exp (-(q * |(t : ℝ)|))
  have hF : Summable f := summable_exp_abs_int q hq
  have hn (t : ℤ) : 0 ≤ f t := (Real.exp_pos _).le
  have hpair := hF.mul_of_nonneg hF hn hn
  have hTri := hF.mul_of_nonneg hpair hn (fun t => mul_nonneg (hn t.1) (hn t.2))
  have hEq (n : Index) :
      Real.exp (-(q * totalShiftLength n)) =
        (fun t : ℤ × ℤ × ℤ => f t.1 * (f t.2.1 * f t.2.2)) (indexTriple n) := by
    unfold totalShiftLength axialLength
    rw [Fin.sum_univ_two]
    change Real.exp _ = f (n 0) * (f (n 1) * f (n 2))
    dsimp only [f]
    rw [← Real.exp_add, ← Real.exp_add]
    change Real.exp (-(q * (|(n 0 : ℝ)| + (|(n 1 : ℝ)| + |(n 2 : ℝ)|)))) = _
    congr 1
    ring
  have h := (Equiv.summable_iff indexTriple).2 hTri
  exact h.congr (fun n => (hEq n).symm)

/-- A coefficient bound on strictly wider axial and angular widths
supplies summability in the source anisotropic degree-four norm. -/
theorem summable_analyticWeight_of_expDecay {X : Type*} [SeminormedAddCommGroup X]
    (A : Index → X) (M α α₀ ρ : ℝ) (γ γ₀ : Fin 2 → ℝ)
    (hM : 0 ≤ M) (hρ : 0 < ρ) (hα : α + ρ ≤ α₀)
    (hγ : ∀ j, γ j + ρ ≤ γ₀ j)
    (hDecay : ∀ n, ‖A n‖ ≤ M * Real.exp (-(α₀*axialLength n + transverseWeight γ₀ n))) :
    Summable (fun n => anisotropicAnalyticWeight α γ n * ‖A n‖) := by
  let q := ρ/2
  let K := ((4 : ℕ).factorial : ℝ) * Real.exp q / q^4
  have hq : 0 < q := div_pos hρ (by norm_num)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hL (n : Index) : 0 ≤ totalShiftLength n :=
    add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hW (n : Index) : α * axialLength n + transverseWeight γ n + ρ * totalShiftLength n ≤
      α₀ * axialLength n + transverseWeight γ₀ n := by
    have hAx := mul_le_mul_of_nonneg_right hα (abs_nonneg (n 0 : ℝ))
    have hAng : transverseWeight γ n + ρ * ∑ j : Fin 2, |(n j.succ : ℝ)| ≤ transverseWeight γ₀ n := by
      unfold transverseWeight
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j _
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (hγ j) (abs_nonneg _)
    unfold totalShiftLength
    rw [mul_add]
    change (α+ρ) * axialLength n ≤ α₀ * axialLength n at hAx
    rw [add_mul] at hAx
    linarith only [hAx,hAng]
  have hE (n : Index) :
      Real.exp (α * axialLength n + transverseWeight γ n -
        (α₀ * axialLength n + transverseWeight γ₀ n)) ≤
      Real.exp (-(ρ * totalShiftLength n)) :=
    Real.exp_le_exp.mpr (by linarith only [hW n])
  have hPoly (n : Index) : (1 + axialLength n + transverseLength n)^4 ≤
      K * Real.exp (q * totalShiftLength n) := by
    have hLen : 1 + axialLength n + transverseLength n ≤ 1 + totalShiftLength n := by
      unfold totalShiftLength
      linarith only [transverseLength_le_abs_sum n]
    have hNonneg : 0 ≤ 1 + axialLength n + transverseLength n := by
      unfold axialLength transverseLength
      positivity
    exact (pow_le_pow_left₀ hNonneg hLen _).trans (power_le_exp_with_margin 4 q _ hq (hL n))
  refine ((summable_exp_totalShiftLength q hq).mul_left (M*K)).of_nonneg_of_le
    (fun n => mul_nonneg (anisotropicAnalyticWeight_nonneg _ _ _) (norm_nonneg _)) ?_
  intro n
  calc
    _ ≤ anisotropicAnalyticWeight α γ n *
        (M * Real.exp (-(α₀ * axialLength n + transverseWeight γ₀ n))) :=
      mul_le_mul_of_nonneg_left (hDecay n) (anisotropicAnalyticWeight_nonneg _ _ _)
    _ = ((1 + axialLength n + transverseLength n)^4 * M) *
        Real.exp (α * axialLength n + transverseWeight γ n -
          (α₀ * axialLength n + transverseWeight γ₀ n)) := by
      unfold anisotropicAnalyticWeight
      rw [sub_eq_add_neg, Real.exp_add (α * axialLength n + transverseWeight γ n)
        (-(α₀ * axialLength n + transverseWeight γ₀ n))]
      ring
    _ ≤ (K * Real.exp (q * totalShiftLength n) * M) *
        Real.exp (-(ρ * totalShiftLength n)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (hPoly n) hM) (hE n)
        (Real.exp_pos _).le (mul_nonneg (mul_nonneg hK (Real.exp_pos _).le) hM)
    _ = _ := by
      have hQ : q * totalShiftLength n + -(ρ * totalShiftLength n) = -(q * totalShiftLength n) := by
        dsimp only [q]
        ring
      rw [← hQ, Real.exp_add]
      ring

end PeriodicAcoustic.Class21
