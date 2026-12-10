import PeriodicAcoustic.AxialResistanceFibre
import PeriodicAcoustic.Class49LowWindow
import PeriodicAcoustic.CosineResistance

/-! The physical resistance proof for the Class 49 axial coefficient. -/

noncomputable section

open AddCircle MeasureTheory UnitAddTorus

namespace PeriodicAcoustic.Class49

attribute [local instance] circleHaarMeasureSpace

private abbrev C₁ := AddCircle (1 : ℝ)

private theorem fourier_eval_add_circle (n : ℤ) (x y : C₁) :
    fourier n (x + y) = fourier n x * fourier n y := by
  simp only [fourier_apply, smul_add, toCircle_add, Circle.coe_mul]

private theorem exists_axial_translate (z : C₁) : ∃ b : C₁, fourier 2 b = fourier 1 z := by
  induction z using QuotientAddGroup.induction_on with
  | _ y =>
    refine ⟨((y/2 : ℝ) : C₁), ?_⟩
    simp only [fourier_coe_apply, Complex.ofReal_div, Complex.ofReal_ofNat, Int.cast_ofNat,
      Int.cast_one, Complex.ofReal_one, mul_one, div_one]
    congr 1
    ring

private theorem alpha2_orbit_translate (x : Cell) : ∃ b : C₁, ∀ t : C₁,
    alpha2 (AxialResistance.orbit x t) = 1 + (49/50 : ℝ) * (fourier 2 (t+b)).re := by
  obtain ⟨b, hb⟩ := exists_axial_translate (x 2)
  have hc : mFourier (g 2 0 1) x = fourier 2 (x 0) * fourier 1 (x 2) := by
    simp [mFourier, Fin.prod_univ_three, g]
  refine ⟨x 0 + b, fun t => ?_⟩
  rw [alpha2, cosine, AxialResistance.mode_orbit, hc, ← hb]
  simp only [g, Matrix.cons_val_zero, fourier_eval_add_circle]
  rw [mul_comm (fourier 2 (x 0) * fourier 2 b) (fourier 2 t)]

private theorem fourier_second_half : fourier (2 : ℤ) AxialResistance.half = (1 : ℂ) := by
  unfold AxialResistance.half
  rw [fourier_coe_apply]
  convert Complex.exp_two_pi_mul_I using 1
  push_cast
  ring

theorem alpha2_axial_resistance (x : Cell) :
    AxialResistance.resistance (fun t => alpha2 (AxialResistance.orbit x t)) = 50 / √99 := by
  obtain ⟨b, hb⟩ := alpha2_orbit_translate x
  unfold AxialResistance.resistance
  simp_rw [hb]
  rw [integral_add_right_eq_self (fun t : C₁ => (1 + (49/50 : ℝ) * (fourier 2 t).re)⁻¹) b]
  exact class49_circle_resistance

theorem alpha2_axial_halfPeriod (x : Cell) (t : C₁) :
    alpha2 (AxialResistance.orbit x (t + AxialResistance.half)) = alpha2 (AxialResistance.orbit x t) := by
  obtain ⟨b, hb⟩ := alpha2_orbit_translate x
  rw [hb, hb, add_right_comm, fourier_eval_add_circle, fourier_second_half, mul_one]

/-- An independent physical proof of the original axial offset by resistance. -/
theorem alpha2_axial_budget_resistance : AxialBudget (16 * Real.sqrt 99 / 50) := by
  apply axial_budget_of_alpha2
  intro u hu
  have hcont : Continuous alpha2 := by
    unfold alpha2 cosine
    fun_prop
  have ha : ∀ x, 0 < alpha2 x := fun x => (by norm_num : (0 : ℝ) < 1/50).trans_le (alpha2_floor x)
  have h := AxialResistance.weak_fibre alpha2 hcont ha (50/√99) alpha2_axial_halfPeriod
    alpha2_axial_resistance sidePhase rfl u hu
  have hy : 0 < Real.sqrt 99 := by positivity
  have hR : 0 < (50 : ℝ)/√99 := div_pos (by norm_num) hy
  have he : (16 : ℝ) / (50/√99) = 16 * √99 / 50 := by field_simp [hy.ne']
  rw [← he, div_mul_eq_mul_div, div_le_iff₀ hR]
  simpa only [mul_comm] using h

end PeriodicAcoustic.Class49
