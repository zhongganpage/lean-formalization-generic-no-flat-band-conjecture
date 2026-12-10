import PeriodicAcoustic.Class69VariationalModulus

/-! A smooth conformal change with the identity lattice marking
preserves the aspect ratio of a rectangular metric. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace PeriodicAcoustic.Class69

private theorem unitRectangle_integral_swap (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
    (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, f (x,y)) =
      ∫ y in (0:ℝ)..1, ∫ x in (0:ℝ)..1, f (x,y) := by
  simp only [intervalIntegral.integral_of_le zero_le_one]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  have hc : IntegrableOn f (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)
      ((volume : Measure ℝ).prod volume) :=
    hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  exact hc.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

private theorem const_of_sq_const_pos (f : ℝ × ℝ → ℝ) (hf : Continuous f)
    (r : ℝ) (hr : 0 < r) (hEq : ∀ z, (f z)^2 = r^2) (z : ℝ × ℝ) :
    f z = f 0 := by
  have hn (w : ℝ × ℝ) : f w ≠ 0 := fun hw => by
    have h := hEq w
    rw [hw,zero_pow (by decide : (2:ℕ) ≠ 0)] at h
    exact (sq_pos_of_pos hr).ne' h.symm
  have hPair : (f z-f 0)*(f z+f 0) = 0 := by
    nlinarith only [hEq z,hEq 0]
  rcases mul_eq_zero.mp hPair with h | h
  · exact sub_eq_zero.mp h
  · have hz : f z = -f 0 := eq_neg_of_add_eq_zero_left h
    have h0 : 0 ∈ range f := by
      rcases lt_or_gt_of_ne (hn 0) with hp | hp
      · exact intermediate_value_univ 0 z hf ⟨hp.le,by rw [hz]; linarith⟩
      · exact intermediate_value_univ z 0 hf ⟨by rw [hz]; linarith,hp.le⟩
    obtain ⟨w,hw⟩ := h0
    exact (hn w hw).elim

private theorem rectangular_ratio_of_weightedColumns
    (a b c d : ℝ × ℝ → ℝ) (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hd : Continuous d)
    (p q r : ℝ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hNonzero : ∀ z, 0 < (a z)^2+(b z)^2)
    (hOrth : ∀ z, a z*c z+b z*d z = 0)
    (hLength : ∀ z, (c z)^2+(d z)^2 = r^2*((a z)^2+(b z)^2))
    (hIntA : (∫ y in (0:ℝ)..1, ∫ x in (0:ℝ)..1, a (x,y)) = p)
    (hIntD : (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, d (x,y)) = q) :
    q/p = r := by
  let ζ (z : ℝ × ℝ) := (a z*d z-b z*c z)/((a z)^2+(b z)^2)
  have hζ : Continuous ζ := ((ha.mul hd).sub (hb.mul hc)).div
    ((ha.pow 2).add (hb.pow 2)) (fun z => (hNonzero z).ne')
  have hC (z : ℝ × ℝ) : c z = -ζ z*b z := by
    dsimp only [ζ]
    field_simp [(hNonzero z).ne']
    nlinarith only [congrArg (fun t => a z*t) (hOrth z)]
  have hD (z : ℝ × ℝ) : d z = ζ z*a z := by
    dsimp only [ζ]
    field_simp [(hNonzero z).ne']
    nlinarith only [congrArg (fun t => b z*t) (hOrth z)]
  have hSq (z : ℝ × ℝ) : (ζ z)^2 = r^2 := by
    apply mul_right_cancel₀ (hNonzero z).ne'
    calc
      (ζ z)^2*((a z)^2+(b z)^2) = (c z)^2+(d z)^2 := by rw [hC z,hD z]; ring
      _ = _ := hLength z
  have hζC (z : ℝ × ℝ) := const_of_sq_const_pos ζ hζ r hr hSq z
  have hqd : q = ζ 0*p := by
    rw [← hIntD,unitRectangle_integral_swap d hd]
    simp_rw [hD,hζC,intervalIntegral.integral_const_mul,hIntA]
  have hpos : 0 < ζ 0 := pos_of_mul_pos_left (hqd ▸ hq) hp.le
  rw [hqd,mul_div_cancel_right₀ _ hp.ne']
  exact (sq_eq_sq₀ hpos.le hr.le).mp (hSq 0)

/-- Rectangular conformal rigidity in terms of the actual coordinate
derivatives of a marked map. The conformal scale may vary freely. -/
theorem rectangular_marked_ratio_eq
    (F : ℝ × ℝ → ℝ × ℝ) (hF : ContDiff ℝ ∞ F) (p q r : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hm₁ : ∀ y, (F (1,y)).1-(F (0,y)).1 = 1)
    (hm₂ : ∀ x, (F (x,1)).2-(F (x,0)).2 = 1)
    (hConformal : ∀ z,
      let X := fderiv ℝ F z (1,0)
      let Y := fderiv ℝ F z (0,1)
      0 < (p*X.1)^2+(q*X.2)^2 ∧
      (p*X.1)*(p*Y.1)+(q*X.2)*(q*Y.2) = 0 ∧
      (p*Y.1)^2+(q*Y.2)^2 = r^2*((p*X.1)^2+(q*X.2)^2)) :
    q/p = r := by
  let X (z : ℝ × ℝ) := fderiv ℝ F z (1,0)
  let Y (z : ℝ × ℝ) := fderiv ℝ F z (0,1)
  have hDer := (contDiff_infty_iff_fderiv.mp hF).2.continuous
  have hX : Continuous X := hDer.clm_apply continuous_const
  have hY : Continuous Y := hDer.clm_apply continuous_const
  have hD₁ (x y : ℝ) : HasDerivAt (fun t => (F (t,y)).1) (X (x,y)).1 x := by
    have hline : HasDerivAt (fun t : ℝ => (t,y)) ((1:ℝ),0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
    have h := ((hF.differentiable (by simp) (x,y)).hasFDerivAt.comp_hasDerivAt x hline)
    exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x h
  have hD₂ (x y : ℝ) : HasDerivAt (fun t => (F (x,t)).2) (Y (x,y)).2 y := by
    have hline : HasDerivAt (fun t : ℝ => (x,t)) ((0:ℝ),1) y :=
      (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
    have h := ((hF.differentiable (by simp) (x,y)).hasFDerivAt.comp_hasDerivAt y hline)
    exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt y h
  have hInt1 (y : ℝ) : (∫ x in (0:ℝ)..1, (X (x,y)).1) = 1 :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hD₁ x y)
      ((hX.fst.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)).trans (hm₁ y)
  have hInt2 (x : ℝ) : (∫ y in (0:ℝ)..1, (Y (x,y)).2) = 1 :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hD₂ x y)
      ((hY.snd.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)).trans (hm₂ x)
  apply rectangular_ratio_of_weightedColumns (fun z => p*(X z).1) (fun z => q*(X z).2)
    (fun z => p*(Y z).1) (fun z => q*(Y z).2)
    (continuous_const.mul hX.fst) (continuous_const.mul hX.snd)
    (continuous_const.mul hY.fst) (continuous_const.mul hY.snd) p q r hp hq hr
    (fun z => (hConformal z).1) (fun z => (hConformal z).2.1) (fun z => (hConformal z).2.2)
  · simp only [intervalIntegral.integral_const_mul,hInt1,mul_one,intervalIntegral.integral_const,
      sub_zero,one_smul]
  · simp only [intervalIntegral.integral_const_mul,hInt2,mul_one,intervalIntegral.integral_const,
      sub_zero,one_smul]

end PeriodicAcoustic.Class69

