import PeriodicAcoustic.Class49Resistance
import PeriodicAcoustic.EtaCorner
import PeriodicAcoustic.HalfTwistResistance

/-! The antiperiodic axial resistance improves the common corner
certificate for every admissible unmatched shear. -/

noncomputable section
open MeasureTheory UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Inertia.R159

attribute [local instance] circleHaarMeasureSpace

private theorem alpha2_le_alpha (x : Cell) : Class49.alpha2 x ≤ Class49.alpha x := by
  have h (r : Index) : Class49.cosine r x ≤ 1 :=
    (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (((mFourier r).norm_coe_le_norm x).trans_eq mFourier_norm))
  linarith only [Class49.alpha_retained x, h (Class49.g 0 1 0), h (Class49.g 0 1 1)]

/-- The two transverse gaps and the half-periodic axial resistance
contribution give a common corner lower bound for all admissible shears. -/
theorem etaField_corner_half_resistance_floor (η : ℝ) (hη : |η| ≤ 1) (u : FormVector corner) :
    (2*Real.pi^2 + 8*Real.sqrt 99/50)*‖u.val‖^2 ≤ (weakForm (etaField η) u u).re := by
  have hc : Continuous Class49.alpha2 := by unfold Class49.alpha2 Class49.cosine; fun_prop
  have ha : ∀ x, 0 < Class49.alpha2 x := fun x => (by norm_num : (0:ℝ) < 1/50).trans_le (Class49.alpha2_floor x)
  have h := AxialResistance.half_twisted_weak_fibre Class49.alpha2 hc ha (50/Real.sqrt 99)
    Class49.alpha2_axial_halfPeriod (fun x => (Class49.alpha2_axial_resistance x).le) corner rfl u
  apply etaField_corner_floor_of_axial η hη u Class49.alpha2 alpha2_le_alpha
    (Class49.alpha2_integrable _) (8*Real.sqrt 99/50)
  have hR : 0 < (50:ℝ)/Real.sqrt 99 := by positivity
  have he : (8:ℝ)/(50/Real.sqrt 99) = 8*Real.sqrt 99/50 := by field_simp
  rw [← he, div_mul_eq_mul_div, div_le_iff₀ hR]
  simpa only [mul_comm] using h

/-- The larger normalized interval furnished by the two half-circuits. -/
theorem etaField_omitted_corner_half_resistance (η : ℝ) (hη : |η| ≤ 1) (e : ℝ)
    (he : e < 1/2 + Real.sqrt 99 / (25*Real.pi^2)) :
    ¬ Present (etaField η) corner (Class49.energy e) := by
  rintro ⟨u,hu,hw⟩
  have h := etaField_corner_half_resistance_floor η hη u
  have hi : (inner ℂ u.val u.val).re = ‖u.val‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  rw [hw u, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hi] at h
  have hmass : 0 < ‖u.val‖^2 := by positivity
  unfold Class49.energy at h
  have he' : 4*Real.pi^2*e < 2*Real.pi^2 + 8*Real.sqrt 99/50 := by
    have hpi : 0 < 25*Real.pi^2 := by positivity
    have ht := (lt_div_iff₀ hpi).mp (show e-1/2 < Real.sqrt 99/(25*Real.pi^2) by linarith)
    linarith only [ht]
  exact (not_lt_of_ge h) (mul_lt_mul_of_pos_right he' hmass)

/-- The weaker full-circuit estimate is also available for the same tensor. -/
theorem etaField_corner_resistance_floor (η : ℝ) (hη : |η| ≤ 1) (u : FormVector corner) :
    (2*Real.pi^2 + 4*Real.sqrt 99/50)*‖u.val‖^2 ≤ (weakForm (etaField η) u u).re := by
  have h := etaField_corner_half_resistance_floor η hη u
  nlinarith only [h,mul_nonneg (Real.sqrt_nonneg 99) (sq_nonneg ‖u.val‖)]

theorem etaField_omitted_corner_resistance (η : ℝ) (hη : |η| ≤ 1) (e : ℝ)
    (he : e < 1/2 + Real.sqrt 99 / (50*Real.pi^2)) :
    ¬ Present (etaField η) corner (Class49.energy e) := by
  apply etaField_omitted_corner_half_resistance η hη e
  have h : Real.sqrt 99 / (50*Real.pi^2) ≤ Real.sqrt 99 / (25*Real.pi^2) :=
    div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) (by nlinarith only [sq_nonneg Real.pi])
  linarith

end PeriodicAcoustic.Inertia.R159
