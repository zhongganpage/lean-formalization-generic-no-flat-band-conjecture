import FlatBands.FourierTorus

/-!
# The Fourier sign test

A sign multiplier for a real diagonal preserves the weighted torus Sobolev
norm. A gap in the diagonal values gives a lower bound for its signed test.
-/

noncomputable section

open scoped ENNReal ComplexConjugate lp

namespace FlatBands.FourierTorus

variable {n : ℕ}

private def flipMode (a : ℝ) (z : ℂ) : ℂ := if 0 ≤ a then z else -z

@[simp]
private lemma norm_flipMode (a : ℝ) (z : ℂ) : ‖flipMode a z‖ = ‖z‖ := by
  unfold flipMode
  split <;> simp

private theorem summable_sq_coeff (u : H1Torus n) :
    Summable (fun m : Fin n → ℤ => ‖u.coeff m‖ ^ 2) := by
  simpa using (lp.memℓp u.coeff).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)

/-- The mode with value `ω m` is negated exactly when it is below `μ`. -/
def signFlip (ω : (Fin n → ℤ) → ℝ) (μ : ℝ) (u : H1Torus n) : H1Torus n where
  coeff := ⟨fun m => flipMode (ω m - μ) (u.coeff m), by
    apply memℓp_gen
    simpa using summable_sq_coeff u⟩
  mem := by
    simpa using u.mem

@[simp]
theorem signFlip_coeff (ω : (Fin n → ℤ) → ℝ) (μ : ℝ) (u : H1Torus n) (m : Fin n → ℤ) :
    (signFlip ω μ u).coeff m = if 0 ≤ ω m - μ then u.coeff m else -u.coeff m := rfl

/-- The sign test preserves the Sobolev norm. -/
theorem norm_signFlip (ω : (Fin n → ℤ) → ℝ) (μ : ℝ) (u : H1Torus n) :
    ‖signFlip ω μ u‖ = ‖u‖ := by
  have hmode (m : Fin n → ℤ) :
      ‖scaleEquiv (signFlip ω μ u) m‖ = ‖scaleEquiv u m‖ := by
    simp only [scaleEquiv_apply, norm_smul]
    change ‖scaleWeight n m‖ * ‖flipMode (ω m - μ) (u.coeff m)‖ =
      ‖scaleWeight n m‖ * ‖u.coeff m‖
    rw [norm_flipMode]
  have hcoeff : ‖scaleEquiv (signFlip ω μ u)‖ = ‖scaleEquiv u‖ :=
    le_antisymm (lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun m => (hmode m).le)
      (lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun m => (hmode m).ge)
  simpa only [LinearIsometryEquiv.norm_map] using hcoeff

theorem signFlip_pairing (ω : (Fin n → ℤ) → ℝ) (μ : ℝ) (u : H1Torus n) (m : Fin n → ℤ) :
    (ω m - μ) * (conj (u.coeff m) * (signFlip ω μ u).coeff m).re =
      |ω m - μ| * ‖u.coeff m‖ ^ 2 := by
  by_cases hm : 0 ≤ ω m - μ
  · rw [signFlip_coeff, if_pos hm, abs_of_nonneg hm, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_re]
  · rw [signFlip_coeff, if_neg hm, abs_of_nonpos (le_of_not_ge hm), mul_neg, Complex.neg_re,
      Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    ring

theorem summable_signFlip_pairing (ω : (Fin n → ℤ) → ℝ) (μ : ℝ) (u : H1Torus n) {C : ℝ}
    (hC : ∀ m, |ω m - μ| ≤ C * weight n m) :
    Summable (fun m : Fin n → ℤ =>
      (ω m - μ) * (conj (u.coeff m) * (signFlip ω μ u).coeff m).re) := by
  have habs : Summable (fun m : Fin n → ℤ => |ω m - μ| * ‖u.coeff m‖ ^ 2) := by
    refine Summable.of_nonneg_of_le ?_ ?_ (u.mem.mul_left C)
    · intro m
      exact mul_nonneg (abs_nonneg _) (sq_nonneg _)
    · intro m
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hC m) (sq_nonneg ‖u.coeff m‖)
  exact habs.congr (fun m => (signFlip_pairing ω μ u m).symm)

private theorem norm_sq_h1TorusToL2 (u : H1Torus n) :
    ‖h1TorusToL2 u‖ ^ 2 = ∑' m, ‖u.coeff m‖ ^ 2 := by
  have hnorm := (fourierRepr n).norm_map (h1TorusToL2 u)
  rw [fourierRepr_h1TorusToL2] at hnorm
  rw [← hnorm]
  simpa using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) u.coeff

/-- A modewise gap gives a lower bound for the entire signed test. -/
theorem gap_le_tsum_signFlip_pairing (ω : (Fin n → ℤ) → ℝ) (μ : ℝ) (u : H1Torus n)
    {δ C : ℝ} (hgap : ∀ m, δ ≤ |ω m - μ|) (hC : ∀ m, |ω m - μ| ≤ C * weight n m) :
    δ * ‖h1TorusToL2 u‖ ^ 2 ≤
      ∑' m, (ω m - μ) * (conj (u.coeff m) * (signFlip ω μ u).coeff m).re := by
  rw [norm_sq_h1TorusToL2, ← tsum_mul_left]
  refine Summable.tsum_le_tsum ?_ ((summable_sq_coeff u).mul_left δ)
    (summable_signFlip_pairing ω μ u hC)
  intro m
  rw [signFlip_pairing]
  exact mul_le_mul_of_nonneg_right (hgap m) (sq_nonneg _)

end FlatBands.FourierTorus
