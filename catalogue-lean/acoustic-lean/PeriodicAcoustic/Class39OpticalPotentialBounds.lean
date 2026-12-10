import PeriodicAcoustic.Class39OpticalDerivativeBounds

/-! Uniform axial derivative bounds for the half-density potential, and
the exact norm relation between ordinary derivatives and momentum powers. -/

noncomputable section

set_option maxHeartbeats 1500000

open Function MeasureTheory Set UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class39

attribute [local instance] circleHaarMeasureSpace

private theorem axialDeriv_smooth {u : Cell → ℝ}
    (hu : SmoothPeriodicScalar (fun x => (u x : ℂ))) :
    SmoothPeriodicScalar (fun x => (realCoordinateDeriv 0 u x : ℂ)) :=
  coordinateDeriv_ofReal u hu 0 ▸ hu.coordinateDerivative 0

private theorem axialIterate_smooth {u : Cell → ℝ}
    (hu : SmoothPeriodicScalar (fun x => (u x : ℂ))) (n : ℕ) :
    SmoothPeriodicScalar (fun x => ((realCoordinateDeriv 0)^[n] u x : ℂ)) := by
  induction n with
  | zero => exact hu
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact axialDeriv_smooth ih

private theorem axialReal_derivAt {u : Cell → ℝ}
    (hu : SmoothPeriodicScalar (fun x => (u x : ℂ))) (x : Cell) :
    HasDerivAt (fun t : ℝ => u (x+coordinateShift 0 t)) (realCoordinateDeriv 0 u x) 0 := by
  have h := hu.hasDerivAt_translate x 0 0
  rw [coordinateShift_zero,add_zero,coordinateDeriv_ofReal u hu 0] at h
  simpa only [Function.comp_def,Complex.reCLM_apply,Complex.ofReal_re] using
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h

private theorem axialReal_deriv_mul {u w : Cell → ℝ}
    (hu : SmoothPeriodicScalar (fun x => (u x : ℂ)))
    (hw : SmoothPeriodicScalar (fun x => (w x : ℂ))) :
    realCoordinateDeriv 0 (u*w) = realCoordinateDeriv 0 u*w+u*realCoordinateDeriv 0 w := by
  funext x
  have h := ((axialReal_derivAt hu x).mul (axialReal_derivAt hw x)).deriv
  rw [coordinateShift_zero,add_zero] at h
  exact h

private theorem axialReal_deriv_add {u w : Cell → ℝ}
    (hu : SmoothPeriodicScalar (fun x => (u x : ℂ)))
    (hw : SmoothPeriodicScalar (fun x => (w x : ℂ))) :
    realCoordinateDeriv 0 (u+w) = realCoordinateDeriv 0 u+realCoordinateDeriv 0 w := by
  funext x
  exact ((axialReal_derivAt hu x).add (axialReal_derivAt hw x)).deriv

private theorem axialReal_iterate_add {u w : Cell → ℝ}
    (hu : SmoothPeriodicScalar (fun x => (u x : ℂ)))
    (hw : SmoothPeriodicScalar (fun x => (w x : ℂ))) (n : ℕ) :
    (realCoordinateDeriv 0)^[n] (u+w) =
      (realCoordinateDeriv 0)^[n] u+(realCoordinateDeriv 0)^[n] w := by
  induction n generalizing u w with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply,axialReal_deriv_add hu hw,ih (axialDeriv_smooth hu) (axialDeriv_smooth hw),
        Function.iterate_succ_apply,Function.iterate_succ_apply]

private theorem axialReal_mul_smooth {u w : Cell → ℝ}
    (hu : SmoothPeriodicScalar (fun x => (u x : ℂ)))
    (hw : SmoothPeriodicScalar (fun x => (w x : ℂ))) :
    SmoothPeriodicScalar (fun x => ((u*w) x : ℂ)) := by
  simp only [Pi.mul_apply,Complex.ofReal_mul]
  exact hu.mul hw

theorem axialDerivativesBounded_fixed_mul :
    ∀ (N : ℕ) (w : Cell → ℝ), SmoothPeriodicScalar (fun x => (w x : ℂ)) →
      ∃ K ≥ 0, ∀ (u : Cell → ℝ), SmoothPeriodicScalar (fun x => (u x : ℂ)) →
        ∀ {B : ℝ}, 0 ≤ B → AxialDerivativesBounded N B u → AxialDerivativesBounded N (K*B) (w*u) := by
  intro N
  induction N with
  | zero =>
      intro w hw
      have hwc : Continuous w := Complex.continuous_re.comp hw.continuous
      obtain ⟨K,hK,hb⟩ := (isCompact_univ.image hwc).isBounded.exists_pos_norm_le
      refine ⟨K,hK.le,fun u hu B hB hb₀ k hk x => ?_⟩
      obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
      change |w x*u x| ≤ K*B
      rw [abs_mul]
      have hw₀ := hb (w x) (mem_image_of_mem _ (mem_univ _))
      rw [Real.norm_eq_abs] at hw₀
      exact mul_le_mul hw₀ (hb₀ 0 le_rfl _) (abs_nonneg _) hK.le
  | succ N ih =>
      intro w hw
      obtain ⟨K,hK,hbase⟩ := ih w hw
      obtain ⟨K₀,hK₀,hbase₀⟩ := ih (realCoordinateDeriv 0 w) (axialDeriv_smooth hw)
      refine ⟨K+(K₀+K),by positivity,fun u hu B hB hb k hk x => ?_⟩
      have hb₀ : AxialDerivativesBounded N B u := fun l hl y => hb l (hl.trans (Nat.le_succ _)) y
      have hb₁ : AxialDerivativesBounded N B (realCoordinateDeriv 0 u) := by
        intro l hl y
        rw [← Function.iterate_succ_apply]
        exact hb (l+1) (Nat.succ_le_succ hl) y
      rcases lt_or_eq_of_le hk with h | rfl
      · exact (hbase u hu hB hb₀ k (Nat.le_of_lt_succ h) x).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (add_nonneg hK₀ hK)) hB)
      · rw [Function.iterate_succ_apply,axialReal_deriv_mul hw hu,
          axialReal_iterate_add (axialReal_mul_smooth (axialDeriv_smooth hw) hu)
            (axialReal_mul_smooth hw (axialDeriv_smooth hu))]
        refine (abs_add_le _ _).trans ?_
        calc
          _ ≤ K₀*B+K*B := add_le_add (hbase₀ u hu hB hb₀ N le_rfl x)
            (hbase (realCoordinateDeriv 0 u) (axialDeriv_smooth hu) hB hb₁ N le_rfl x)
          _ = (K₀+K)*B := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK) hB

private theorem axialReal_div_smooth {u w : Cell → ℝ}
    (hu : SmoothPeriodicScalar (fun x => (u x : ℂ)))
    (hw : SmoothPeriodicScalar (fun x => (w x : ℂ))) (hpos : ∀ x, 0 < w x) :
    SmoothPeriodicScalar (fun x => (u x/w x : ℝ)) := by
  have lift (u : Cell → ℝ) (hu : SmoothPeriodicScalar (fun x => (u x : ℂ))) :
      ContDiff ℝ ∞ (u ∘ torusProjection) := by
    simpa only [Function.comp_def,Complex.reCLM_apply,Complex.ofReal_re] using
      Complex.reCLM.contDiff.comp hu
  exact Complex.ofRealCLM.contDiff.comp ((lift u hu).div (lift w hw) (fun x => (hpos _).ne'))

/-- The half-density potential needs one more axial derivative of the
principal coefficient than the order of the bound required on the potential. -/
theorem axialDensityCorrection_axialDerivativesBounded (N : ℕ) (f : Cell → ℝ)
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ))) (hfpos : ∀ x, 0 < f x) :
    ∃ K ≥ 0, ∀ (u : Cell → ℝ), SmoothPeriodicScalar (fun x => (u x : ℂ)) →
      ∀ {B : ℝ}, 0 ≤ B → AxialDerivativesBounded (N+1) B u →
        AxialDerivativesBounded N (K*B) (axialDensityCorrection u f) := by
  let w₁ := realCoordinateDeriv 0 f/f
  let w₂ := realCoordinateDeriv 0 (realCoordinateDeriv 0 f)/f
  have hs₁ : SmoothPeriodicScalar (fun x => (w₁ x : ℂ)) := axialReal_div_smooth (axialDeriv_smooth hf) hf hfpos
  have hs₂ : SmoothPeriodicScalar (fun x => (w₂ x : ℂ)) :=
    axialReal_div_smooth (axialDeriv_smooth (axialDeriv_smooth hf)) hf hfpos
  obtain ⟨K₁,hK₁,hbound₁⟩ := axialDerivativesBounded_fixed_mul N w₁ hs₁
  obtain ⟨K₂,hK₂,hbound₂⟩ := axialDerivativesBounded_fixed_mul N w₂ hs₂
  refine ⟨K₁+K₂,add_nonneg hK₁ hK₂,fun u hu B hB hb k hk x => ?_⟩
  have he : axialDensityCorrection u f = w₁*realCoordinateDeriv 0 u+w₂*u := by
    funext y
    simp only [axialDensityCorrection,Pi.add_apply,Pi.mul_apply,Pi.div_apply,w₁,w₂]
    ring
  have hb₀ : AxialDerivativesBounded N B u := fun l hl y => hb l (hl.trans (Nat.le_succ _)) y
  have hb₁ : AxialDerivativesBounded N B (realCoordinateDeriv 0 u) := by
    intro l hl y
    rw [← Function.iterate_succ_apply]
    exact hb (l+1) (Nat.succ_le_succ hl) y
  rw [he,axialReal_iterate_add (axialReal_mul_smooth hs₁ (axialDeriv_smooth hu))
    (axialReal_mul_smooth hs₂ hu)]
  refine (abs_add_le _ _).trans ?_
  rw [add_mul]
  exact add_le_add (hbound₁ _ (axialDeriv_smooth hu) hB hb₁ k hk x) (hbound₂ u hu hB hb₀ k hk x)

private theorem scalarMomentum_real_const (z : ℂ) (u : Cell → ℝ)
    (hu : SmoothPeriodicScalar (fun x => (u x : ℂ))) (x : Cell) :
    scalarMomentum 0 (fun x => z*(u x : ℂ)) x = z*(-Complex.I)*(realCoordinateDeriv 0 u x : ℂ) := by
  have h := ((hu.hasDerivAt_translate x 0 0).const_mul z).deriv
  rw [coordinateShift_zero,add_zero,coordinateDeriv_ofReal u hu 0] at h
  change coordinateDeriv 0 (fun y => z*(u y : ℂ)) x = _ at h
  rw [scalarMomentum,h]
  ring

theorem scalarMomentum_iterate_ofReal (u : Cell → ℝ)
    (hu : SmoothPeriodicScalar (fun x => (u x : ℂ))) (n : ℕ) :
    (scalarMomentum 0)^[n] (fun x => (u x : ℂ)) =
      fun x => (-Complex.I)^n*((realCoordinateDeriv 0)^[n] u x : ℂ) := by
  induction n with
  | zero => funext x; simp
  | succ n ih =>
      rw [Function.iterate_succ_apply',ih]
      funext x
      rw [scalarMomentum_real_const _ _ (axialIterate_smooth hu n),pow_succ,
        Function.iterate_succ_apply']

theorem AxialDerivativesBounded.scalarMomentum_bound {N : ℕ} {B : ℝ} {u : Cell → ℝ}
    (h : AxialDerivativesBounded N B u)
    (hu : SmoothPeriodicScalar (fun x => (u x : ℂ))) {n : ℕ} (hn : n ≤ N) (x : Cell) :
    ‖(scalarMomentum 0)^[n] (fun y => (u y : ℂ)) x‖ ≤ B := by
  rw [scalarMomentum_iterate_ofReal u hu n,norm_mul,norm_pow,norm_neg,Complex.norm_I,one_pow,
    one_mul,Complex.norm_real,Real.norm_eq_abs]
  exact h n hn x

end PeriodicAcoustic.Class39

