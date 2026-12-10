import PeriodicAcoustic.Class65HorizontalForce
import PeriodicAcoustic.Class65CrossingEntry

/-! The intra-strip Class 65 crossing pairs are bounded using both
physical horizontal detuning inequalities. -/

noncomputable section

open UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class65.DetuningRegime

theorem removedCrossing_pos (p : DetuningRegime) : 0 < (p.removedCrossing : ℝ) := by
  cases p <;> norm_num [removedCrossing, theta]

/-- A rounded outer-product coefficient dominates its real low-strip
contribution at either imaginary height. -/
theorem lowPlacement_dominates (p : DetuningRegime) (r : ℤ) (x y : ℕ)
    (hr : r.natAbs ≤ p.strip) (hr' : (r-1).natAbs ≤ p.strip) :
    (p.removedCrossing : ℝ)*((x : ℝ)/1000000)*((y : ℝ)/1000000)/
      ((p.verticalGap r : ℝ)*(p.verticalGap (r-1) : ℝ)) ≤
        (p.lowPlacement r x y : ℝ)/100000000 := by
  have hr₁ : 0 < p.verticalGap r := p.verticalGap_pos hr
  have hr₂ : 0 < p.verticalGap (r-1) := p.verticalGap_pos hr'
  have hr₁' : 0 < (p.verticalGap r : ℝ) := by exact_mod_cast hr₁
  have hr₂' : 0 < (p.verticalGap (r-1) : ℝ) := by exact_mod_cast hr₂
  have h := Class62.le_mul_roundUpQuotient (p.removedCrossingTenThousand*x*y)
    (100000000*p.verticalGap r*p.verticalGap (r-1)) (by positivity)
  have hR : (p.removedCrossingTenThousand : ℝ)*x*y ≤
      (100000000*(p.verticalGap r : ℝ)*(p.verticalGap (r-1) : ℝ))*(p.lowPlacement r x y : ℝ) := by
    exact_mod_cast h
  have hBulk : ((p.removedCrossingTenThousand : ℝ)*x*y)/
      (100000000*(p.verticalGap r : ℝ)*(p.verticalGap (r-1) : ℝ)) ≤ p.lowPlacement r x y :=
    (div_le_iff₀ (by positivity)).mpr (hR.trans_eq (mul_comm _ _))
  have hc : (p.removedCrossing : ℝ) = (p.removedCrossingTenThousand : ℝ)/10000 := by
    simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using
      congrArg (fun q : ℚ => (q : ℝ)) p.removedCrossing_exact
  rw [hc]
  calc
    _ = (((p.removedCrossingTenThousand : ℝ)*x*y)/
        (100000000*(p.verticalGap r : ℝ)*(p.verticalGap (r-1) : ℝ)))/100000000 := by
      field_simp [hr₁'.ne', hr₂'.ne']
      ring
    _ ≤ _ := div_le_div_of_nonneg_right hBulk (by norm_num)

/-- The physical pair bound for every crossing whose two vertical endpoints
lie in the strip. Both factors are the exact rounded force used by the test. -/
theorem abs_lowCrossing_pairing_le (p : DetuningRegime) {e β : ℝ}
    (hβ : Class62.HorizontalSquaresAvoid e p.lowerOffset p.upperMargin β)
    (u : formGraph 0) (hu : p.normalizedPencil e (zeroVerticalPhase β) u = 0)
    (n r : ℤ) (hr : r.natAbs ≤ p.strip) (hr' : (r-1).natAbs ≤ p.strip) :
    let f := formGraphValue 0 u
    |(⟪(Complex.I*((p.removedCrossing : ℝ) : ℂ)) • horizontalFourierRow f (n-2) (r-1),
      horizontalFourierRow f n r⟫_ℂ).re| ≤
      (p.removedCrossing : ℝ)*(p.horizontalForceGridBound f (n-2) (r-1)/(p.verticalGap (r-1) : ℝ))*
        (p.horizontalForceGridBound f n r/(p.verticalGap r : ℝ)) := by
  dsimp only
  let f := formGraphValue 0 u
  set V := horizontalFourierRow f (n-2) (r-1)
  set W := horizontalFourierRow f n r
  have hv := p.horizontalFourierRow_norm_le_gridBound_div_gap hβ u hu (n-2) (r-1) hr'
  have hw := p.horizontalFourierRow_norm_le_gridBound_div_gap hβ u hu n r hr
  have hc := p.removedCrossing_pos.le
  have hnorm : ‖(Complex.I*((p.removedCrossing : ℝ) : ℂ)) • V‖ =
      (p.removedCrossing : ℝ)*‖V‖ := by
    rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hc]
  calc
    _ ≤ ‖(Complex.I*((p.removedCrossing : ℝ) : ℂ)) • V‖*‖W‖ :=
      (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
    _ = (p.removedCrossing : ℝ)*‖V‖*‖W‖ := by rw [hnorm]
    _ ≤ _ := by
      have hv' : ‖V‖ ≤ p.horizontalForceGridBound f (n-2) (r-1)/(p.verticalGap (r-1) : ℝ) := hv
      have hw' : ‖W‖ ≤ p.horizontalForceGridBound f n r/(p.verticalGap r : ℝ) := hw
      exact mul_le_mul (mul_le_mul_of_nonneg_left hv' hc) hw' (norm_nonneg _)
        (mul_nonneg hc ((norm_nonneg _).trans hv'))

end PeriodicAcoustic.Class65.DetuningRegime
