import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

/-! Dyadic damping beats any geometric stage prefactor, including
the weaker cubic collar loss in the quadratic bootstrap. -/

noncomputable section

open Filter
open scoped Topology

namespace PeriodicAcoustic.Class24

theorem tendsto_shifted_polynomial_div_dyadic :
    Tendsto (fun j : ℕ => ((j : ℝ)+2)^4/(2 : ℝ)^j) atTop (𝓝 0) := by
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt 4 (show (1 : ℝ) < 2 by norm_num)).comp
    (tendsto_add_atTop_nat 2)
  have h := ht.const_mul (4 : ℝ)
  have he (j : ℕ) : 4*((((j+2 : ℕ) : ℝ)^4)/(2 : ℝ)^(j+2)) =
      ((j : ℝ)+2)^4/(2 : ℝ)^j := by
    rw [Nat.cast_add,pow_add]
    norm_num
    field_simp
  simpa only [Function.comp_apply,mul_zero,he] using h

theorem summable_geometric_mul_exp_neg_dyadic_cubic
    (R a : ℝ) (hR : 0 ≤ R) (ha : 0 < a) :
    Summable (fun j : ℕ => R^j*Real.exp (-a*(2 : ℝ)^j/((j : ℝ)+2)^3)) := by
  let B := R+1
  have hB : 0 < B := by dsimp only [B]; positivity
  have hTiny : ∀ᶠ j : ℕ in atTop, ((j : ℝ)+2)^4/(2 : ℝ)^j < a/B :=
    (tendsto_order.1 tendsto_shifted_polynomial_div_dyadic).2 _ (div_pos ha hB)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hTiny
  rw [← summable_nat_add_iff N]
  refine Real.summable_exp_neg_nat.of_nonneg_of_le (fun j => by positivity) ?_
  intro k
  let j := k+N
  have hj : N ≤ j := Nat.le_add_left _ _
  have hz : 0 < (j : ℝ)+2 := by positivity
  have hd : 0 < (2 : ℝ)^j := pow_pos (by norm_num) _
  have hSmall := (div_lt_iff₀ hd).mp (hN j hj)
  have hLarge : B*((j : ℝ)+2)^4 ≤ a*(2 : ℝ)^j := by
    refine (mul_le_mul_of_nonneg_left hSmall.le hB.le).trans_eq ?_
    rw [← mul_assoc,mul_comm B (a/B),div_mul_cancel₀ _ hB.ne']
  have hBound : B*(j : ℝ) ≤ a*(2 : ℝ)^j/((j : ℝ)+2)^3 := by
    apply (le_div_iff₀ (pow_pos hz _)).mpr
    calc
      _ ≤ B*((j : ℝ)+2)*((j : ℝ)+2)^3 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) hB.le) (pow_nonneg hz.le _)
      _ = B*((j : ℝ)+2)^4 := by ring
      _ ≤ _ := hLarge
  have hRe : R ≤ Real.exp R := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp R)
  have hPow : R^j ≤ Real.exp ((j : ℝ)*R) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hR hRe _
  calc
    R^j*Real.exp (-a*(2 : ℝ)^j/((j : ℝ)+2)^3)
        ≤ Real.exp ((j : ℝ)*R)*Real.exp (-a*(2 : ℝ)^j/((j : ℝ)+2)^3) :=
      mul_le_mul_of_nonneg_right hPow (Real.exp_nonneg _)
    _ ≤ Real.exp (-(j : ℝ)) := by
      rw [← Real.exp_add,Real.exp_le_exp,neg_mul,neg_div]
      dsimp only [B] at hBound
      linarith only [hBound]
    _ ≤ Real.exp (-(k : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have h : (k : ℝ) ≤ j := by exact_mod_cast (Nat.le_add_right k N)
      linarith only [h]

end PeriodicAcoustic.Class24
