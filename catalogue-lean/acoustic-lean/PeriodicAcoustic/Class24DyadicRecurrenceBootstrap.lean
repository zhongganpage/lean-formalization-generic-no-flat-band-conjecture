import PeriodicAcoustic.Class24DyadicCutoffChoice
import PeriodicAcoustic.Class24MixedRecurrence

/-! Uniform cutoff and initial amplitude for the mixed recurrence
with dyadically increasing Fourier cutoffs and shrinking collars. -/

noncomputable section

namespace PeriodicAcoustic.Class24

theorem exists_stretched_dyadic_recurrence_bootstrap
    (P : ℝ → ℕ → ℝ) (A R a κ : ℝ) (p : ℕ)
    (hA : 0 ≤ A) (hR : 0 ≤ R) (hκ : 0 < κ) (hκa : κ < a)
    (hP₀ : ∀ K ≥ 1, ∀ j, 0 ≤ P K j)
    (hP : ∀ K ≥ 1, ∀ j : ℕ, P K j ≤ A*K^p*R^j) :
    ∃ K₀ ≥ (1 : ℝ), ∃ ε₀ > 0, ∀ (ε : ℝ), 0 ≤ ε → ε ≤ ε₀ → ∀ (u : ℕ → ℝ),
      (∀ j, 0 ≤ u j) →
      u 0 ≤ ε*Real.exp (-κ*K₀*dyadicQuadraticScale 0) →
      (∀ j, u (j+1) ≤ P K₀ j*(Real.exp (-a*K₀*dyadicQuadraticScale j)*u j+(u j)^2)) →
      ∀ j, u j ≤ ε*Real.exp (-κ*K₀*dyadicQuadraticScale j) := by
  obtain ⟨K₀,hK₀,hLinearCap⟩ := exists_uniform_scaled_dyadic_damping A R (a-κ) p hA hR (sub_pos.mpr hκa)
  have hKPos : 0 < K₀ := zero_lt_one.trans_le hK₀
  let s (j : ℕ) := κ*K₀*dyadicQuadraticScale j
  let L (j : ℕ) := a*K₀*dyadicQuadraticScale j
  let r := 2*κ*K₀
  have hr : 0 < r := by dsimp only [r]; positivity
  let W (j : ℕ) := P K₀ j*Real.exp (-r*dyadicCubicScale j)
  have hW₀ (j : ℕ) : 0 ≤ W j := mul_nonneg (hP₀ K₀ hK₀ j) (Real.exp_nonneg _)
  have hW : Summable W := by
    have hD : Summable (fun j => R^j*Real.exp (-r*dyadicCubicScale j)) := by
      simpa only [dyadicCubicScale,mul_div_assoc] using summable_geometric_mul_exp_neg_dyadic_cubic R r hR hr
    refine (hD.mul_left (A*K₀^p)).of_nonneg_of_le hW₀ ?_
    intro j
    change P K₀ j*Real.exp (-r*dyadicCubicScale j) ≤
      (A*K₀^p)*(R^j*Real.exp (-r*dyadicCubicScale j))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hP K₀ hK₀ j) (Real.exp_nonneg _)
  let M := ∑' j, W j
  have hM : 0 ≤ M := tsum_nonneg hW₀
  let ε₀ := 1/(2*(1+M))
  have hε₀ : 0 < ε₀ := by dsimp only [ε₀]; positivity
  refine ⟨K₀,hK₀,ε₀,hε₀,fun ε hε hεSmall u hu hInit hStep => ?_⟩
  have hLinear (j : ℕ) : P K₀ j*Real.exp (-(L j+s j-s (j+1))) ≤ 1/2 := by
    have hNext : dyadicQuadraticScale (j+1) ≤ 2*dyadicQuadraticScale j := by
      have h := two_dyadicQuadraticScale_sub_succ_ge j
      have h0 := (dyadicCubicScale_pos j).le
      linarith only [h,h0]
    have hMargin : (a-κ)*K₀*dyadicCubicScale j ≤ L j+s j-s (j+1) := by
      calc
        _ ≤ (a-κ)*K₀*dyadicQuadraticScale j :=
          mul_le_mul_of_nonneg_left (dyadicCubicScale_le_quadratic j)
            (mul_nonneg (sub_nonneg.mpr hκa.le) hKPos.le)
        _ = L j+s j-(κ*K₀)*(2*dyadicQuadraticScale j) := by dsimp only [L,s]; ring
        _ ≤ _ := sub_le_sub_left (mul_le_mul_of_nonneg_left hNext (mul_nonneg hκ.le hKPos.le)) _
    calc
      _ ≤ (A*K₀^p*R^j)*Real.exp (-(L j+s j-s (j+1))) :=
        mul_le_mul_of_nonneg_right (hP K₀ hK₀ j) (Real.exp_nonneg _)
      _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hMargin)) ?_).trans
          (by simpa only [neg_mul] using hLinearCap j)
        positivity
  have hQuadratic (j : ℕ) : ε*P K₀ j*Real.exp (-(2*s j-s (j+1))) ≤ 1/2 := by
    have hMargin : r*dyadicCubicScale j ≤ 2*s j-s (j+1) := by
      have h := mul_le_mul_of_nonneg_left (two_dyadicQuadraticScale_sub_succ_ge j)
        (mul_nonneg hκ.le hKPos.le)
      dsimp only [r,s]
      calc
        _ = κ*K₀*(2*dyadicCubicScale j) := by ring
        _ ≤ _ := h
        _ = _ := by ring
    have hWM : W j ≤ M := hW.le_tsum j (fun k _ => hW₀ k)
    have hSmall : ε*M ≤ 1/2 := by
      calc
        _ ≤ ε₀*M := mul_le_mul_of_nonneg_right hεSmall hM
        _ ≤ ε₀*(1+M) := mul_le_mul_of_nonneg_left (by linarith only []) hε₀.le
        _ = _ := by
          dsimp only [ε₀]
          field_simp [show 1+M ≠ 0 by positivity]
    calc
      _ ≤ (ε*P K₀ j)*Real.exp (-r*dyadicCubicScale j) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by rw [neg_mul]; exact neg_le_neg hMargin))
          (mul_nonneg hε (hP₀ K₀ hK₀ j))
      _ = ε*W j := by dsimp only [W]; ring
      _ ≤ ε*M := mul_le_mul_of_nonneg_left hWM hε
      _ ≤ _ := hSmall
  have hInit' : u 0 ≤ ε*Real.exp (-s 0) := by simpa only [s,neg_mul] using hInit
  have hStep' (j : ℕ) : u (j+1) ≤ P K₀ j*(Real.exp (-L j)*u j+(u j)^2) := by
    simpa only [L,neg_mul] using hStep j
  have hBound := stretched_mixed_recurrence_le_profile u (P K₀) s L ε hε hu (hP₀ K₀ hK₀)
    hInit' hStep' hLinear hQuadratic
  simpa only [s,neg_mul] using hBound

end PeriodicAcoustic.Class24
