import PeriodicAcoustic.ResidualDensity

/-! The diagonal Fourier estimate at the Thomas complex phase. This estimate
also controls a bounded perturbation acting on the full `ℓ²` Fourier space. -/

noncomputable section

open scoped BigOperators ENNReal

namespace PeriodicAcoustic

/-- The first phase component is π+iτ and the others are zero. -/
def thomasPhase (τ : ℝ) : Fin 3 → ℂ :=
  fun j => if j = 0 then (Real.pi : ℂ) + (τ : ℂ) * Complex.I else 0

/-- At a complex phase the Fourier Laplacian uses squares, with no conjugation. -/
def complexFreeSymbol (z : Fin 3 → ℂ) (n : Index) : ℂ :=
  ∑ j, ((((2 * Real.pi * (n j : ℝ) : ℝ) : ℂ) + z j)^2)

theorem thomas_im (τ E : ℝ) (n : Index) :
    (complexFreeSymbol (thomasPhase τ) n - (E : ℂ)).im =
      2 * Real.pi * τ * (2 * (n 0 : ℝ) + 1) := by
  simp [complexFreeSymbol, thomasPhase, Fin.sum_univ_three, pow_two,
    Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im]
  ring

theorem thomas_symbol_lower (τ E : ℝ) (n : Index) :
    2 * Real.pi * |τ| ≤ ‖complexFreeSymbol (thomasPhase τ) n - (E : ℂ)‖ := by
  have odd : (1 : ℤ) ≤ |2 * n 0 + 1| := by
    have hn : 2 * n 0 + 1 ≠ 0 := by omega
    have hp : 0 < |2 * n 0 + 1| := abs_pos.mpr hn
    omega
  have odd' : (1 : ℝ) ≤ |2 * (n 0 : ℝ) + 1| := by exact_mod_cast odd
  have hl : 2 * Real.pi * |τ| ≤
      |(complexFreeSymbol (thomasPhase τ) n - (E : ℂ)).im| := by
    rw [thomas_im, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_pos Real.pi_pos]
    simpa only [mul_one] using
      (mul_le_mul_of_nonneg_left odd' (show 0 ≤ 2 * Real.pi * |τ| by positivity))
  exact hl.trans (Complex.abs_im_le_norm _)

/-- A uniformly nonzero Fourier diagonal prevents cancellation by a bounded
operator whose norm is strictly smaller. -/
theorem eq_zero_of_diagonal_and_bounded_perturbation (q : Index → ℂ) (C : ℝ)
    (hdiag : ∀ n, C ≤ ‖q n‖) (W : FourierL2 →L[ℂ] FourierL2) (hW : ‖W‖ < C)
    (u : FourierL2) (heq : ∀ n, q n * u n = (W u) n) : u = 0 := by
  have hC : 0 ≤ C := (norm_nonneg W).trans hW.le
  have hs (v : FourierL2) : HasSum (fun n => ‖v n‖^2) (‖v‖^2) := by
    have h := (lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num) v)
    simpa using h
  have hm := ((hs u).mul_left (C^2)).summable
  have hb : C^2 * ‖u‖^2 ≤ ‖W u‖^2 := by
    rw [← ((hs u).mul_left (C^2)).tsum_eq, ← (hs (W u)).tsum_eq]
    refine hm.tsum_le_tsum (fun n => ?_) (hs (W u)).summable
    rw [← mul_pow, ← heq, norm_mul]
    exact (sq_le_sq₀ (mul_nonneg hC (norm_nonneg _)) (by positivity)).mpr
      (mul_le_mul_of_nonneg_right (hdiag n) (norm_nonneg _))
  by_contra hn
  have hu : 0 < ‖u‖ := norm_pos_iff.mpr hn
  have hlt : ‖W u‖ < C * ‖u‖ := (W.le_opNorm u).trans_lt (mul_lt_mul_of_pos_right hW hu)
  have hsq := (sq_lt_sq₀ (norm_nonneg (W u)) (mul_nonneg hC hu.le)).mpr hlt
  exact (not_lt_of_ge hb) (by simpa only [mul_pow] using hsq)

/-- With the Thomas phase, an ℓ² null vector of the free diagonal plus an
arbitrary bounded perturbation vanishes as soon as the strict norm gap holds. -/
theorem thomas_eq_zero_of_bounded_perturbation (τ E : ℝ)
    (W : FourierL2 →L[ℂ] FourierL2) (hW : ‖W‖ < 2 * Real.pi * |τ|)
    (u : FourierL2) (heq : ∀ n, (complexFreeSymbol (thomasPhase τ) n - (E : ℂ)) * u n =
      (W u) n) : u = 0 :=
  eq_zero_of_diagonal_and_bounded_perturbation _ _ (thomas_symbol_lower τ E) W hW u heq

end PeriodicAcoustic
