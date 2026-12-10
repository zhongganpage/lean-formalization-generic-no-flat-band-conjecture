import PeriodicAcoustic.Class39ReferenceTraceTails
import PeriodicAcoustic.Class37StrongTransverse

/-! The free-shell row bound depends only on the zeroth and first
axial derivative budgets and the sizes of the bounded potentials. -/

noncomputable section

open UnitAddTorus

namespace PeriodicAcoustic.Class39

open Class37 Class38 Class43

attribute [local instance] circleHaarMeasureSpace

theorem halfShiftReferenceRowCap_le_of_derivative_budget
    (J : ℕ) (s : ℂ) (α : Cell → ℝ) (hα : Continuous α)
    (hαs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    {A₀ A₁ a₀ : ℝ} (ha₀ : 0 ≤ a₀) (hA₀ : ∀ x, |α x| ≤ A₀)
    (hA₁ : ∀ x, ‖scalarMomentum 0 (fun y => (α y : ℂ)) x‖ ≤ A₁)
    (W V : CellL2 →L[ℂ] CellL2) :
    halfShiftReferenceRowCap J s α hα hαs a₀ W V ≤
      max A₀ a₀*(2*Real.pi*J+‖s‖)^2+A₁*(2*Real.pi*J+‖s‖)+‖W‖+‖V‖ := by
  let d := 2*Real.pi*J+‖s‖
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have h₀ : 0 ≤ A₀ := (abs_nonneg _).trans (hA₀ 0)
  have h₁ : 0 ≤ A₁ := (norm_nonneg _).trans (hA₁ 0)
  have hm : ‖axialProfileMultiplier α hα‖ ≤ A₀ :=
    axialProfileMultiplier_opNorm_le_cap α hα h₀ hA₀
  have hD : ‖smoothL2Mul (scalarMomentum 0 (fun x => (α x : ℂ)))
      (smooth_scalarMomentum hαs 0)‖ ≤ A₁ := smoothL2Mul_opNorm_le_of_pointwise _ _ h₁ hA₁
  have ha : ‖axialProfileMultiplier (fun _ : Cell => a₀) continuous_const‖ ≤ a₀ :=
    axialProfileMultiplier_opNorm_le_cap _ continuous_const ha₀ (fun _ => (abs_of_nonneg ha₀).le)
  have hc : SmoothPeriodicScalar (fun _ : Cell => (a₀ : ℂ)) := contDiff_const
  have hD₀ : ‖smoothL2Mul (scalarMomentum 0 (fun _ : Cell => (a₀ : ℂ)))
      (smooth_scalarMomentum hc 0)‖ ≤ A₁ := by
    apply smoothL2Mul_opNorm_le_of_pointwise _ _ h₁
    intro x
    simpa only [scalarMomentum,coordinateDeriv,deriv_const,mul_zero,norm_zero] using h₁
  unfold halfShiftReferenceRowCap
  apply max_le
  · change ‖axialProfileMultiplier α hα‖*d^2+_+‖W+V‖ ≤ _
    have hfirst := mul_le_mul_of_nonneg_right (hm.trans (le_max_left A₀ a₀)) (sq_nonneg d)
    have hsecond := mul_le_mul_of_nonneg_right hD hd
    calc
      _ ≤ max A₀ a₀*d^2+A₁*d+(‖W‖+‖V‖) :=
        add_le_add (add_le_add hfirst hsecond) (norm_add_le _ _)
      _ = _ := by dsimp only [d]; ring
  · change ‖axialProfileMultiplier (fun _ : Cell => a₀) continuous_const‖*d^2+_+‖V‖ ≤ _
    have hfirst := mul_le_mul_of_nonneg_right (ha.trans (le_max_right A₀ a₀)) (sq_nonneg d)
    have hsecond := mul_le_mul_of_nonneg_right hD₀ hd
    calc
      _ ≤ max A₀ a₀*d^2+A₁*d+(‖W‖+‖V‖) :=
        add_le_add (add_le_add hfirst hsecond) (le_add_of_nonneg_left (norm_nonneg _))
      _ = _ := by dsimp only [d]; ring

end PeriodicAcoustic.Class39
