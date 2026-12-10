import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! The binomial Lie-series majorant and accumulation of tag-specific
width costs in the fixed-direction comparison. -/

open scoped BigOperators

namespace PeriodicAcoustic

private theorem binomial_div_factorial (a b : ℝ) (n : ℕ) :
    (a + b) ^ n / (n.factorial : ℝ) =
      ∑ k ∈ Finset.range (n + 1),
        (a ^ k / (k.factorial : ℝ)) * (b ^ (n - k) / ((n - k).factorial : ℝ)) := by
  rw [add_pow, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hfac : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hp₁ : (n.factorial : ℝ) ≠ 0 := by positivity
  have hp₂ : (k.factorial : ℝ) ≠ 0 := by positivity
  have hp₃ : ((n - k).factorial : ℝ) ≠ 0 := by positivity
  field_simp [hp₁, hp₂, hp₃]
  linear_combination a ^ k * b ^ (n - k) * hfac

/-- Absolute convergence and the sharp geometric-series majorant used for
nonzero fast tags. The term linear in depth is independent of the tag. -/
theorem fixedDirection_lieSeriesMajorant {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hsmall : Real.exp 1 * B < 1) :
    Summable (fun n : ℕ => (A + n * B) ^ n / (n.factorial : ℝ)) ∧
      (∑' n : ℕ, (A + n * B) ^ n / (n.factorial : ℝ)) ≤
        Real.exp (Real.exp 1 * A) / (1 - Real.exp 1 * B) := by
  let f (k : ℕ) := (Real.exp 1 * A) ^ k / (k.factorial : ℝ)
  let g (m : ℕ) := (Real.exp 1 * B) ^ m
  have hf : HasSum f (Real.exp (Real.exp 1 * A)) := by
    rw [congrFun Real.exp_eq_exp_ℝ (Real.exp 1 * A)]
    exact NormedSpace.expSeries_div_hasSum_exp (Real.exp 1 * A)
  have hg := hasSum_geometric_of_lt_one (mul_nonneg (Real.exp_nonneg 1) hB) hsmall
  have hfn : ∀ k, 0 ≤ f k := fun k => by dsimp [f]; positivity
  have hgn : ∀ m, 0 ≤ g m := fun m => by dsimp [g]; positivity
  have hf' : Summable fun k => ‖f k‖ := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hfn _)] using hf.summable
  have hg' : Summable fun m => ‖g m‖ := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hgn _)] using hg.summable
  have hs := hasSum_sum_range_mul_of_summable_norm hf' hg'
  have hn (n : ℕ) : 0 ≤ (A + n * B) ^ n / (n.factorial : ℝ) := by positivity
  have hmajor (n : ℕ) :
      (A + n * B) ^ n / (n.factorial : ℝ) ≤ ∑ k ∈ Finset.range (n + 1), f k * g (n - k) := by
    rw [binomial_div_factorial]
    apply Finset.sum_le_sum
    intro k hk
    have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have h := Real.pow_div_factorial_le_exp (x := (n : ℝ)) (by positivity) (n - k)
    have hexp : Real.exp (n : ℝ) = Real.exp 1 ^ k * Real.exp 1 ^ (n - k) := by
      calc
        _ = Real.exp 1 ^ n := by simpa using Real.exp_nat_mul 1 n
        _ = _ := by rw [← pow_add, Nat.add_sub_of_le hkn]
    calc
      _ = (A ^ k / (k.factorial : ℝ) * B ^ (n - k)) *
            ((n : ℝ) ^ (n - k) / ((n - k).factorial : ℝ)) := by
        rw [mul_pow]
        ring
      _ ≤ (A ^ k / (k.factorial : ℝ) * B ^ (n - k)) * Real.exp (n : ℝ) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = f k * g (n - k) := by
        rw [hexp]
        simp only [f, g, mul_pow]
        ring
  have hm := Summable.of_nonneg_of_le hn hmajor hs.summable
  refine ⟨hm, (Summable.tsum_le_tsum hmajor hm hs.summable).trans_eq ?_⟩
  rw [hs.tsum_eq, hf.tsum_eq, hg.tsum_eq, div_eq_mul_inv]

/-- An absolutely convergent Lie series inherits the scalar majorant in
any complete coefficient norm. -/
theorem fixedDirection_lieCarry {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (u : E) (words : ℕ → E) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hsmall : Real.exp 1 * B < 1)
    (hwords : ∀ n : ℕ, ‖words n‖ ≤ (A + n * B) ^ n / (n.factorial : ℝ) * ‖u‖) :
    Summable words ∧
      ‖∑' n, words n‖ ≤ Real.exp (Real.exp 1 * A) / (1 - Real.exp 1 * B) * ‖u‖ := by
  obtain ⟨hm, ht⟩ := fixedDirection_lieSeriesMajorant hA hB hsmall
  have hw := Summable.of_nonneg_of_le (fun n => norm_nonneg (words n)) hwords (hm.mul_right ‖u‖)
  refine ⟨hw.of_norm, (norm_tsum_le_tsum_norm hw).trans ?_⟩
  calc
    _ ≤ ∑' n : ℕ, (A + n * B) ^ n / (n.factorial : ℝ) * ‖u‖ :=
      Summable.tsum_le_tsum hwords hw (hm.mul_right ‖u‖)
    _ ≤ _ := by
      rw [tsum_mul_right]
      exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)

/-- A bracket estimate on each retained collar for the fixed total depth
gives factorially normalized Lie words. Each depth may use its own collar. -/
theorem fixedDirection_lieWords_of_depthBounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (u : E) (iterate : ℕ → ℕ → E) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hsmall : Real.exp 1 * B < 1) (hzero : ∀ n, iterate n 0 = u)
    (hstep : ∀ n j, j < n → ‖iterate n (j + 1)‖ ≤ (A + n * B) * ‖iterate n j‖) :
    Summable (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • iterate n n) ∧
      ‖∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • iterate n n‖ ≤
        Real.exp (Real.exp 1 * A) / (1 - Real.exp 1 * B) * ‖u‖ := by
  apply fixedDirection_lieCarry u _ hA hB hsmall
  intro n
  have hbound (j : ℕ) (hj : j ≤ n) : ‖iterate n j‖ ≤ (A + n * B) ^ j * ‖u‖ := by
    induction j with
    | zero => simp [hzero]
    | succ j ih =>
      calc
        _ ≤ (A + n * B) * ‖iterate n j‖ := hstep n j (by omega)
        _ ≤ (A + n * B) * ((A + n * B) ^ j * ‖u‖) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)
        _ = _ := by rw [pow_succ]; ring
  calc
    _ = ((n.factorial : ℝ)⁻¹) * ‖iterate n n‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    _ ≤ ((n.factorial : ℝ)⁻¹) * ((A + n * B) ^ n * ‖u‖) :=
      mul_le_mul_of_nonneg_left (hbound n le_rfl) (by positivity)
    _ = _ := by rw [div_eq_mul_inv]; ring

private theorem inv_one_sub_le_exp {x : ℝ} (hx : 0 ≤ x) (hh : x ≤ 1 / 2) :
    (1 - x)⁻¹ ≤ Real.exp (2 * x) := by
  rw [← one_div]
  apply (div_le_iff₀ (by linarith : 0 < 1 - x)).mpr
  calc
    1 ≤ (2 * x + 1) * (1 - x) := by nlinarith [mul_nonneg hx (show 0 ≤ 1 - 2 * x by linarith)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by linarith)

/-- The right Neumann bound and the Lie denominator accumulate in one
tag-independent exponential. Only the tag displacement uses Fourier width. -/
theorem fixedDirection_stageCarry (mass next L B r : ℝ)
    (hmass : 0 ≤ mass) (hB : 0 ≤ B) (hr : 0 ≤ r)
    (hBsmall : Real.exp 1 * B ≤ 1 / 2) (hrsmall : r ≤ 1 / 2)
    (hnext : next ≤ Real.exp (Real.exp 1 * L * B) / (1 - Real.exp 1 * B) *
      (1 - r)⁻¹ * mass) :
    next ≤ Real.exp (Real.exp 1 * L * B + 2 * Real.exp 1 * B + 2 * r) * mass := by
  have h₁ := inv_one_sub_le_exp (mul_nonneg (Real.exp_nonneg _) hB) hBsmall
  have h₂ := inv_one_sub_le_exp hr hrsmall
  calc
    next ≤ Real.exp (Real.exp 1 * L * B) *
        ((1 - Real.exp 1 * B)⁻¹ * (1 - r)⁻¹) * mass := by
      simpa only [div_eq_mul_inv, mul_assoc] using hnext
    _ ≤ Real.exp (Real.exp 1 * L * B) *
        (Real.exp (2 * (Real.exp 1 * B)) * Real.exp (2 * r)) * mass := by
      apply mul_le_mul_of_nonneg_right _ hmass
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      exact mul_le_mul h₁ h₂ (inv_nonneg.mpr (by linarith)) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring

/-- Stage-dependent momentum losses enter through the sum of generator
budgets, with the fast and winding displacement kept out of the stage count. -/
theorem fixedDirection_iteratedCarry (mass B r : ℕ → ℝ) (L : ℝ) (n : ℕ)
    (hmass : ∀ i, 0 ≤ mass i) (hB : ∀ i, 0 ≤ B i) (hr : ∀ i, 0 ≤ r i)
    (hBsmall : ∀ i, Real.exp 1 * B i ≤ 1 / 2) (hrsmall : ∀ i, r i ≤ 1 / 2)
    (hnext : ∀ i, mass (i + 1) ≤ Real.exp (Real.exp 1 * L * B i) /
      (1 - Real.exp 1 * B i) * (1 - r i)⁻¹ * mass i) :
    mass n ≤ Real.exp (Real.exp 1 * L * (∑ i ∈ Finset.range n, B i) +
      2 * Real.exp 1 * (∑ i ∈ Finset.range n, B i) +
      2 * (∑ i ∈ Finset.range n, r i)) * mass 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (fixedDirection_stageCarry (mass n) (mass (n + 1)) L (B n) (r n)
      (hmass n) (hB n) (hr n) (hBsmall n) (hrsmall n) (hnext n)).trans ?_
    refine (mul_le_mul_of_nonneg_left ih (Real.exp_nonneg _)).trans_eq ?_
    rw [← mul_assoc, ← Real.exp_add, Finset.sum_range_succ, Finset.sum_range_succ]
    congr 2
    ring

/-- The accumulated tag-independent norm change leaves the input order in
the small parameter unchanged. The broad, native and winding labels spend
exactly their own widths before any aliases are combined. -/
theorem fixedDirection_threeWidthCarry {ι : Type*} (T : Finset ι)
    (input output : ι → ℝ) (jS jZ k : ι → ℤ) (R N K C D W Z U : ℝ)
    (hR : 0 < R)
    (hOut : ∀ j ∈ T, output j ≤ Real.exp (D + (C / R) *
      (R * |(jS j : ℝ)| + N * |(jZ j : ℝ)| + K * |(k j : ℝ)|)) * input j) :
    (∑ j ∈ T, Real.exp ((W - C) * |(jS j : ℝ)| + (Z - C * (N / R)) * |(jZ j : ℝ)| +
      (U - C * (K / R)) * |(k j : ℝ)|) * output j) ≤
       Real.exp D * (∑ j ∈ T, Real.exp (W * |(jS j : ℝ)| +
         Z * |(jZ j : ℝ)| + U * |(k j : ℝ)|) * input j) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  refine (mul_le_mul_of_nonneg_left (hOut j hj) (Real.exp_nonneg _)).trans_eq ?_
  rw [← mul_assoc, ← Real.exp_add, ← mul_assoc, ← Real.exp_add]
  congr 2
  field_simp [hR.ne']
  ring

/-- Keep a fixed positive native longitudinal width. The gauge and Lie factors
can first be paid on the broad strip, and the winding is then arbitrary
before choosing the final large scale. -/
theorem fixedDirection_chooseWidthScales (C G wZ wK wL : ℝ)
    (hC : 0 ≤ C) (hG : 0 ≤ G) (hZ : 0 < wZ) (hK : 0 < wK) (hL : 0 < wL) :
    ∃ κ W : ℝ, 0 < κ ∧ κ < 1 ∧ C * κ < wZ / 2 ∧ C + G / κ < W ∧
      ∀ K : ℝ, 0 ≤ K → ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀,
        (C + G / κ) * K / R < wK / 2 ∧ (G / κ) / R < wL / 2 := by
  let κ := min (1 / 2) (wZ / (2 * (C + 1)))
  have hκ : 0 < κ := lt_min (by norm_num) (by positivity)
  have hκhalf : κ ≤ 1 / 2 := min_le_left _ _
  have hκZ : κ ≤ wZ / (2 * (C + 1)) := min_le_right _ _
  have hZ' := (le_div_iff₀ (by positivity : 0 < 2 * (C + 1))).mp hκZ
  refine ⟨κ, C + G / κ + 1, hκ, by linarith, by nlinarith, by linarith, ?_⟩
  intro K hK₀
  let a := (C + G / κ) * K
  let b := G / κ
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := div_nonneg hG hκ.le
  let R₀ := 1 + a / (wK / 2) + b / (wL / 2)
  have hR₀ : 0 < R₀ := by dsimp [R₀]; positivity
  refine ⟨R₀, hR₀, fun R hR => ?_⟩
  have hR' : 0 < R := hR₀.trans_le hR
  have ha' : a / (wK / 2) < R := by
    have hb' : 0 ≤ b / (wL / 2) := by positivity
    dsimp [R₀] at hR
    linarith
  have hb' : b / (wL / 2) < R := by
    have ha' : 0 ≤ a / (wK / 2) := by positivity
    dsimp [R₀] at hR
    linarith
  constructor
  · exact (div_lt_iff₀ hR').2 (by
      simpa only [mul_comm R] using (div_lt_iff₀ (by positivity : 0 < wK / 2)).1 ha')
  · exact (div_lt_iff₀ hR').2 (by
      simpa only [mul_comm R] using (div_lt_iff₀ (by positivity : 0 < wL / 2)).1 hb')

private theorem stageSquare_times_halves_le (j : ℕ) :
    ((j : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ j ≤ 3 := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    by_cases h₀ : j = 0
    · subst j
      norm_num
    by_cases h₁ : j = 1
    · subst j
      norm_num
    have hj : (2 : ℝ) ≤ j := by exact_mod_cast (show 2 ≤ j by omega)
    have hSquare : ((j : ℝ) + 1 + 1) ^ 2 * (1 / 2) ≤ ((j : ℝ) + 1) ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ (j : ℝ) - 2 by linarith) (by positivity : 0 ≤ (j : ℝ) + 2)]
    calc
      _ = (((j : ℝ) + 1 + 1) ^ 2 * (1 / 2)) * (1 / 2 : ℝ) ^ j := by
        rw [Nat.cast_succ, pow_succ (1 / 2 : ℝ) j]
        ring
      _ ≤ ((j : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ j :=
        mul_le_mul_of_nonneg_right hSquare (by positivity)
      _ ≤ 3 := ih

/-- A geometric entrance envelope gives both the total O(1/R) use of the
weak generators and uniform control of their future loss divided by the
protected collar margin proportional to (j+1)^(-2). -/
theorem fixedDirection_geometricStageBudget (σ : ℕ → ℝ) {C R : ℝ}
    (hC : 0 ≤ C) (hR : 0 < R) (hσ : ∀ j, 0 ≤ σ j)
    (hdecay : ∀ j, σ j ≤ (C / R) * (1 / 2 : ℝ) ^ j) :
    Summable σ ∧ (∑' j, σ j) ≤ 2 * (C / R) ∧
      ∀ j, (∑' l, σ (j + l)) * ((j : ℝ) + 1) ^ 2 * R ≤ 6 * C := by
  have hg : HasSum (fun l : ℕ => (1 / 2 : ℝ) ^ l) 2 := by
    convert hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num) using 1
    norm_num
  have hs (j : ℕ) : HasSum (fun l => (C / R) * (1 / 2 : ℝ) ^ (j + l))
      (2 * (C / R) * (1 / 2 : ℝ) ^ j) := by
    rw [show 2 * (C / R) * (1 / 2 : ℝ) ^ j = ((C / R) * (1 / 2 : ℝ) ^ j) * 2 by ring]
    simpa only [pow_add, mul_assoc] using hg.mul_left ((C / R) * (1 / 2 : ℝ) ^ j)
  have htail (j : ℕ) : Summable (fun l => σ (j + l)) ∧
      (∑' l, σ (j + l)) ≤ 2 * (C / R) * (1 / 2 : ℝ) ^ j := by
    have hS := Summable.of_nonneg_of_le (fun l => hσ (j + l)) (fun l => hdecay (j + l)) (hs j).summable
    exact ⟨hS, (Summable.tsum_le_tsum (fun l => hdecay (j + l)) hS (hs j).summable).trans_eq
      (hs j).tsum_eq⟩
  refine ⟨by simpa only [zero_add] using (htail 0).1,
    by simpa only [zero_add, pow_zero, mul_one] using (htail 0).2, fun j => ?_⟩
  calc
    _ ≤ 2 * (C / R) * (1 / 2 : ℝ) ^ j * ((j : ℝ) + 1) ^ 2 * R :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (htail j).2 (sq_nonneg _)) hR.le
    _ = 2 * C * (((j : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ j) := by field_simp [hR.ne']
    _ ≤ 6 * C := by
      have hh := mul_le_mul_of_nonneg_left (stageSquare_times_halves_le j) (show 0 ≤ 2 * C by positivity)
      linarith only [hh]

end PeriodicAcoustic
