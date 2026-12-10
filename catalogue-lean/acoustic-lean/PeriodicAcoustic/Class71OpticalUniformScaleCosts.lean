import PeriodicAcoustic.Class71OpticalLowerCosts
import PeriodicAcoustic.Class71OpticalAffineGauge

/-! Uniform bounds for the real gauge correction over bounded
transverse scales. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class71

attribute [local instance] circleHaarMeasureSpace

theorem exists_opticalQuadraticScale_lowerCosts
    (bbar w W₀ W₁ : C(Cell,ℝ)) (W : ℝ → C(Cell,ℝ))
    (hW : ∀ d, W d = W₀+d^2 • W₁) (hb : ∀ x, 0 < bbar x) (hw : ∀ x, 0 ≤ w x)
    (J : CellL2 →L[ℂ] CellL2) (hJ : ∀ f, ‖J f‖ ≤ ‖f‖) (dmax : ℝ) :
    ∃ CW Cp : ℝ, 0 ≤ CW ∧ 0 ≤ Cp ∧
      ∀ d, 0 ≤ d → d ≤ dmax →
        (∀ x, (-CW)*bbar x ≤ w x*W d x) ∧
        ∀ f : CellL2, |(inner ℂ (J f) (realProfileMul (W d) f)).im| ≤ Cp*opticalWeightedMass bbar f := by
  obtain ⟨x₀,_,hmin⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set Cell).Nonempty)
    bbar.continuous.continuousOn
  let m := bbar x₀
  have hm : 0 < m := hb x₀
  let M := ‖W₀‖+dmax^2*‖W₁‖
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  let Cp := M/m
  let CW := M*‖w‖/m
  have hCp : 0 ≤ Cp := div_nonneg hM hm.le
  have hCW : 0 ≤ CW := div_nonneg (mul_nonneg hM (norm_nonneg _)) hm.le
  refine ⟨CW,Cp,hCW,hCp,fun d hd hD => ?_⟩
  have hSq : d^2 ≤ dmax^2 := pow_le_pow_left₀ hd hD 2
  have hBound (x : Cell) : |W d x| ≤ M := by
    rw [hW,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul]
    calc
      _ ≤ |W₀ x|+|d^2*W₁ x| := abs_add_le _ _
      _ = |W₀ x|+d^2*|W₁ x| := by rw [abs_mul (d^2),abs_of_nonneg (sq_nonneg d)]
      _ ≤ _ := add_le_add
        (by simpa only [Real.norm_eq_abs] using W₀.norm_coe_le_norm x)
        (mul_le_mul hSq (by simpa only [Real.norm_eq_abs] using W₁.norm_coe_le_norm x)
          (abs_nonneg _) (sq_nonneg _))
  constructor
  · intro x
    have h1 : -M ≤ W d x := by linarith only [hBound x,neg_le_abs (W d x)]
    have h2 : w x ≤ ‖w‖ := (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs] using w.norm_coe_le_norm x)
    have hCeq : CW*m = M*‖w‖ := div_mul_cancel₀ _ hm.ne'
    calc
      _ ≤ (-CW)*m := mul_le_mul_of_nonpos_left (hmin (mem_univ x)) (neg_nonpos.mpr hCW)
      _ = (-M)*‖w‖ := by rw [neg_mul,hCeq,neg_mul]
      _ ≤ (-M)*w x := mul_le_mul_of_nonpos_left h2 (neg_nonpos.mpr hM)
      _ = w x*(-M) := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (hw x)
  · intro f
    have hf : ‖realProfileMul (W d) f‖ ≤ M*‖f‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [realProfileMul_ae (W d) f] with x hx
      rw [hx,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hBound x) (norm_nonneg _)
    have hMass := opticalWeightedMass_floor bbar m (fun x => hmin (mem_univ x)) f
    have hScale := mul_le_mul_of_nonneg_left hMass hCp
    have hCe : Cp*m = M := div_mul_cancel₀ _ hm.ne'
    rw [← mul_assoc,hCe] at hScale
    calc
      _ ≤ ‖inner ℂ (J f) (realProfileMul (W d) f)‖ := Complex.abs_im_le_norm _
      _ ≤ ‖J f‖*‖realProfileMul (W d) f‖ := norm_inner_le_norm _ _
      _ ≤ ‖f‖*(M*‖f‖) := mul_le_mul (hJ f) hf (norm_nonneg _) (norm_nonneg _)
      _ = M*‖f‖^2 := by ring
      _ ≤ _ := hScale

end PeriodicAcoustic.Class71

