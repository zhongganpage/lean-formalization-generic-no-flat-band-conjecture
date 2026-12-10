import PeriodicAcoustic.Class49LowWindow

/-! The exact first two zero-axial transverse shell levels at the marked
side phase close the Class 50 window from its strict mean-zero gap. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class50

open Class49

attribute [local instance] circleHaarMeasureSpace

private theorem zeroAxialMode_test (u : FormVector sidePhase) (n : Index) (hn : n 0 = 0) :
    weakForm tensor.field (modeVector sidePhase n) u =
      (modeWeight sidePhase n : ℂ) * inner ℂ (modeVector sidePhase n).val u.val := by
  rw [← weakForm_mode_left]
  have hg : (modeVector sidePhase n).grad 0 = 0 := by simp [modeVector,momentum,sidePhase,hn]
  apply integral_congr_ae
  have hz : ∀ᵐ x ∂(volume : Measure Cell), ((modeVector sidePhase n).grad 0) x = 0 := by
    rw [hg]
    exact Lp.coeFn_zero ..
  filter_upwards [hz] with x hx
  simp [pairing, Fin.sum_univ_three, field_eq, identityField, hx, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]

private theorem oddSquare_one_or_nine (m : ℤ) : (2*m+1)^2 = 1 ∨ 9 ≤ (2*m+1)^2 := by
  by_cases hm : m = -1 ∨ m = 0
  · rcases hm with rfl | rfl <;> norm_num
  have hbig : 3 ≤ |2*m+1| := by
    by_cases h : 0 ≤ m
    · rw [abs_of_nonneg (by omega)]
      omega
    · rw [abs_of_neg (by omega)]
      omega
  right
  simpa only [sq_abs,show (3 : ℤ)^2 = 9 by norm_num] using
    (sq_le_sq₀ (by norm_num : (0:ℤ) ≤ 3) (abs_nonneg _)).2 hbig

/-- At the zero-axial side phase the ground shell has energy 2π²
and all other transverse labels have energy at least 10π². -/
theorem zeroAxial_sidePhase_shell (n : Index) (hn : n 0 = 0) :
    modeWeight sidePhase n = 2*Real.pi^2 ∨ 10*Real.pi^2 ≤ modeWeight sidePhase n := by
  have he : modeWeight sidePhase n = Real.pi^2 * (((2*n 1+1)^2+(2*n 2+1)^2 : ℤ):ℝ) := by
    simp [modeWeight,momentum,sidePhase,Fin.sum_univ_three,hn]
    ring
  rw [he]
  rcases oddSquare_one_or_nine (n 1) with h₁ | h₁ <;>
    rcases oddSquare_one_or_nine (n 2) with h₂ | h₂
  · left
    norm_num [h₁,h₂]
    ring
  all_goals
    right
    have hsum : (10:ℤ) ≤ (2*n 1+1)^2+(2*n 2+1)^2 := by omega
    rw [mul_comm 10]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hsum) (sq_nonneg Real.pi)

private theorem zeroAxialMean_of_sidePhase_off_shell (u : FormVector sidePhase) (E : ℝ)
    (hE : E < 10*Real.pi^2) (hne : E ≠ 2*Real.pi^2)
    (hw : ∀ v, weakForm tensor.field v u = (E:ℂ)*inner ℂ v.val u.val) : ZeroAxialMean u.val := by
  intro n hn
  have h := hw (modeVector sidePhase n)
  rw [zeroAxialMode_test u n hn] at h
  change _ * inner ℂ (mFourierBasis n) u.val = _ * inner ℂ (mFourierBasis n) u.val at h
  rw [← HilbertBasis.repr_apply_apply,mFourierBasis_repr] at h
  by_contra hc
  have he := Complex.ofReal_injective (mul_right_cancel₀ hc h)
  rcases zeroAxial_sidePhase_shell n hn with hz | hz
  · exact hne (he.symm.trans hz)
  · linarith only [he,hz,hE]

/-- The strict side-phase mean-zero estimate closes the source Class 50
interval. Only the first zero-axial shell needs a different phase. -/
theorem noFlatOn_Class50_window_of_meanZero_gap
    (hGap : ∀ u : FormVector sidePhase, ZeroAxialMean u.val → u.val ≠ 0 →
      ((779/200 : ℝ)*Real.pi^2)*‖u.val‖^2 < (weakForm tensor.field u u).re) :
    NoFlatOn tensor.field (Icc 0 ((779/200 : ℝ)*Real.pi^2)) := by
  intro E hE
  by_cases he : E = 2*Real.pi^2
  · refine ⟨corner,?_⟩
    rw [he,show 2*Real.pi^2 = energy (1/2) by unfold energy; ring]
    exact omitted_corner (1/2) (by norm_num)
  refine ⟨sidePhase,?_⟩
  rintro ⟨u,hu,hw⟩
  have hE' : E < 10*Real.pi^2 := by nlinarith only [hE.2,sq_pos_of_pos Real.pi_pos]
  have h := hGap u (zeroAxialMean_of_sidePhase_off_shell u E hE' he hw) hu
  have hh : (inner ℂ u.val u.val).re = ‖u.val‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  rw [hw u,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,hh] at h
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hE.2 (sq_nonneg _))) h

end PeriodicAcoustic.Class50
