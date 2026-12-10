import PeriodicAcoustic.Class39OpticalFourierSlices

/-! A fixed optical pullback preserves uniform axial derivative bounds
at every finite order, independently of transverse regularity bounds. -/

noncomputable section

set_option maxHeartbeats 1700000

open Function MeasureTheory Set UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class39

open Class37 Class43
attribute [local instance] circleHaarMeasureSpace

/-- Bounds on ordinary axial derivatives through the indicated order. -/
def AxialDerivativesBounded (N : ℕ) (B : ℝ) (u : Cell → ℝ) : Prop :=
  ∀ k ≤ N, ∀ x, |(realCoordinateDeriv 0)^[k] u x| ≤ B

private theorem real_axialDeriv_smooth {u : Cell → ℝ}
    (hu : SmoothPeriodicScalar (fun x => (u x : ℂ))) :
    SmoothPeriodicScalar (fun x => (realCoordinateDeriv 0 u x : ℂ)) :=
  coordinateDeriv_ofReal u hu 0 ▸ hu.coordinateDerivative 0

private theorem real_axial_lift_smooth {u : Cell → ℝ}
    (hu : SmoothPeriodicScalar (fun x => (u x : ℂ))) : ContDiff ℝ ∞ (u ∘ torusProjection) := by
  simpa only [Function.comp_def,Complex.reCLM_apply,Complex.ofReal_re] using
    Complex.reCLM.contDiff.comp hu

private theorem real_axial_div_smooth {u w : Cell → ℝ}
    (hu : SmoothPeriodicScalar (fun x => (u x : ℂ)))
    (hw : SmoothPeriodicScalar (fun x => (w x : ℂ))) (hpos : ∀ x, 0 < w x) :
    SmoothPeriodicScalar (fun x => (u x/w x : ℝ)) :=
  Complex.ofRealCLM.contDiff.comp ((real_axial_lift_smooth hu).div
    (real_axial_lift_smooth hw) (fun x => (hpos (torusProjection x)).ne'))

private theorem axial_smooth_add {u w : Cell → ℝ}
    (hu : SmoothPeriodicScalar (fun x => (u x : ℂ)))
    (hw : SmoothPeriodicScalar (fun x => (w x : ℂ))) :
    SmoothPeriodicScalar (fun x => ((u+w) x : ℂ)) := by
  simp only [Pi.add_apply,Complex.ofReal_add]
  exact hu.add hw

private theorem realTranslate_hasDerivAt {u : Cell → ℝ}
    (hu : SmoothPeriodicScalar (fun x => (u x : ℂ))) (x : Cell) :
    HasDerivAt (fun t : ℝ => u (x+coordinateShift 0 t)) (realCoordinateDeriv 0 u x) 0 := by
  have h := hu.hasDerivAt_translate x 0 0
  rw [coordinateShift_zero,add_zero,coordinateDeriv_ofReal u hu 0] at h
  simpa only [Function.comp_def,Complex.reCLM_apply,Complex.ofReal_re] using
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h

private theorem real_axialDeriv_add {u w : Cell → ℝ}
    (hu : SmoothPeriodicScalar (fun x => (u x : ℂ)))
    (hw : SmoothPeriodicScalar (fun x => (w x : ℂ))) :
    realCoordinateDeriv 0 (u+w) = realCoordinateDeriv 0 u+realCoordinateDeriv 0 w := by
  funext x
  exact ((realTranslate_hasDerivAt hu x).add (realTranslate_hasDerivAt hw x)).deriv

private theorem real_axialDeriv_iterate_add {u w : Cell → ℝ}
    (hu : SmoothPeriodicScalar (fun x => (u x : ℂ)))
    (hw : SmoothPeriodicScalar (fun x => (w x : ℂ))) (n : ℕ) :
    (realCoordinateDeriv 0)^[n] (u+w) =
      (realCoordinateDeriv 0)^[n] u+(realCoordinateDeriv 0)^[n] w := by
  induction n generalizing u w with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply,real_axialDeriv_add hu hw,ih (real_axialDeriv_smooth hu) (real_axialDeriv_smooth hw),
        Function.iterate_succ_apply,Function.iterate_succ_apply]

private theorem axial_slice_add_real (s t : ℝ) (y : TransverseCell) :
    axialCirclePoint ((s+t : ℝ) : UnitAddCircle) y =
      axialCirclePoint (s : UnitAddCircle) y+coordinateShift 0 t := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [axialCirclePoint,coordinateShift]

private theorem axial_slice_hasDerivAt {u : Cell → ℝ}
    (hu : SmoothPeriodicScalar (fun x => (u x : ℂ))) (t : ℝ) (y : TransverseCell) :
    HasDerivAt (fun s : ℝ => u (axialCirclePoint (s : UnitAddCircle) y))
      (realCoordinateDeriv 0 u (axialCirclePoint (t : UnitAddCircle) y)) t := by
  have ht : HasDerivAt (fun s : ℝ => u (axialCirclePoint ((t+s : ℝ) : UnitAddCircle) y))
      (realCoordinateDeriv 0 u (axialCirclePoint (t : UnitAddCircle) y)) (t-t) := by
    simpa only [sub_self,axial_slice_add_real] using realTranslate_hasDerivAt hu (axialCirclePoint (t : UnitAddCircle) y)
  have he (s : ℝ) : t+(s-t) = s := by ring
  simpa only [he] using ht.comp_sub_const t t

private theorem axial_slice_deriv {u : Cell → ℝ} {t v : ℝ} {y : TransverseCell}
    (h : HasDerivAt (fun s : ℝ => u (axialCirclePoint (s : UnitAddCircle) y)) v t) :
    realCoordinateDeriv 0 u (axialCirclePoint (t : UnitAddCircle) y) = v := by
  have hh := (show HasDerivAt (fun s : ℝ => u (axialCirclePoint (s : UnitAddCircle) y)) v (0+t) from
    by simpa only [zero_add] using h).comp_add_const 0 t
  have he : (fun z : ℝ => u (axialCirclePoint ((z+t : ℝ) : UnitAddCircle) y)) =
      fun z => u (axialCirclePoint (t : UnitAddCircle) y+coordinateShift 0 z) := by
    funext z
    rw [add_comm z t,axial_slice_add_real]
  rw [he] at hh
  exact hh.deriv

private theorem axial_slice_J {j : ℝ → ℝ} {J : Cell → ℝ}
    (hJ : ∀ x : Phase, J (torusProjection x) = j (x 0)) (t : ℝ) (y : TransverseCell) :
    J (axialCirclePoint (t : UnitAddCircle) y) = j t := by
  obtain ⟨u,hu⟩ := torusProjection_quotient.surjective (axialCirclePoint (t : UnitAddCircle) y)
  let x := Function.update u 0 t
  have hx : torusProjection x = axialCirclePoint (t : UnitAddCircle) y := by
    funext i
    by_cases hi : i = 0
    · subst i
      change ((x 0 : ℝ) : UnitAddCircle) = (t : UnitAddCircle)
      simp [x]
    · change ((x i : ℝ) : UnitAddCircle) = axialCirclePoint (t : UnitAddCircle) y i
      rw [show x i = u i from Function.update_of_ne hi _ _,← hu]
      rfl
  rw [← hx,hJ]
  simp [x]

/-- A fixed scalar weight in the original physical coordinates, followed
by the inverse optical chart. -/
def axialOpticalWeightedPullback (ψ : Fin 3 → Cell → ℝ) (w u : Cell → ℝ) (x : Cell) : ℝ :=
  w (displacementMap ψ x)*u (displacementMap ψ x)

theorem axialOpticalWeightedPullback_smooth (ψ : Fin 3 → Cell → ℝ) (hψ : SmoothDisplacement ψ)
    (w u : Cell → ℝ) (hw : SmoothPeriodicScalar (fun x => (w x : ℂ)))
    (hu : SmoothPeriodicScalar (fun x => (u x : ℂ))) :
    SmoothPeriodicScalar (fun x => (axialOpticalWeightedPullback ψ w u x : ℂ)) := by
  change ContDiff ℝ ∞ (fun y : Phase => (axialOpticalWeightedPullback ψ w u (torusProjection y) : ℂ))
  simp only [axialOpticalWeightedPullback,← displacementLift_descends,Complex.ofReal_mul]
  exact (hw.mul hu).comp hψ.lift

/-- This two-term derivative identity closes under iteration. It
differentiates the varying coefficient only in its axial coordinate. -/
theorem axialOpticalWeightedPullback_deriv
    {j : ℝ → ℝ} {C : AxialOpticalChart j} {J : Cell → ℝ}
    (D : AxialOpticalDisplacement C J)
    (hJ : ∀ x : Phase, J (torusProjection x) = j (x 0)) (hjpos : ∀ t, 0 < j t)
    (w u : Cell → ℝ) (hw : SmoothPeriodicScalar (fun x => (w x : ℂ)))
    (hu : SmoothPeriodicScalar (fun x => (u x : ℂ))) :
    realCoordinateDeriv 0 (axialOpticalWeightedPullback D.ψ w u) =
      axialOpticalWeightedPullback D.ψ (realCoordinateDeriv 0 w/J) u+
      axialOpticalWeightedPullback D.ψ (w/J) (realCoordinateDeriv 0 u) := by
  funext x
  obtain ⟨s,hs⟩ := QuotientAddGroup.mk_surjective (x 0)
  let y := transversePoint x
  have hx : axialCirclePoint (s : UnitAddCircle) y = x := by
    funext i
    refine Fin.cases hs (fun _ => rfl) i
  rw [← hx]
  let t := C.map.symm s
  let z := axialCirclePoint (t : UnitAddCircle) y
  have hd := ((axial_slice_hasDerivAt hw t y).mul (axial_slice_hasDerivAt hu t y)).comp s
    (C.inverse_deriv s (hjpos t).ne')
  have he :
      (fun v : ℝ => axialOpticalWeightedPullback D.ψ w u (axialCirclePoint (v : UnitAddCircle) y)) =
      (fun v : ℝ => w (axialCirclePoint (v : UnitAddCircle) y)*u (axialCirclePoint (v : UnitAddCircle) y)) ∘
        C.map.symm := by
    funext v
    simp only [axialOpticalWeightedPullback,axialOptical_inverse_slice D,Function.comp_apply]
  have hder : realCoordinateDeriv 0 (axialOpticalWeightedPullback D.ψ w u)
      (axialCirclePoint (s : UnitAddCircle) y) =
        (realCoordinateDeriv 0 w z*u z+w z*realCoordinateDeriv 0 u z)*(j t)⁻¹ := by
    apply axial_slice_deriv
    rw [he]
    exact hd
  rw [hder]
  simp only [Pi.add_apply,axialOpticalWeightedPullback,axialOptical_inverse_slice D,Pi.div_apply]
  rw [axial_slice_J hJ]
  dsimp [t,z]
  ring

/-- The derivative scale of the weighted pullback depends only on the
fixed chart and weight, not on the transverse derivatives of the family. -/
theorem axialOpticalWeightedPullback_axialDerivativesBounded
    {j : ℝ → ℝ} {C : AxialOpticalChart j} {J : Cell → ℝ}
    (D : AxialOpticalDisplacement C J)
    (hJ : ∀ x : Phase, J (torusProjection x) = j (x 0)) (hjpos : ∀ t, 0 < j t)
    (hJs : SmoothPeriodicScalar (fun x => (J x : ℂ))) :
    ∀ (N : ℕ) (w : Cell → ℝ), SmoothPeriodicScalar (fun x => (w x : ℂ)) →
      ∃ K ≥ 0, ∀ (u : Cell → ℝ), SmoothPeriodicScalar (fun x => (u x : ℂ)) →
        ∀ {B : ℝ}, 0 ≤ B → AxialDerivativesBounded N B u →
          AxialDerivativesBounded N (K*B) (axialOpticalWeightedPullback D.ψ w u) := by
  have hJpos (x : Cell) : 0 < J x := by
    obtain ⟨v,rfl⟩ := torusProjection_quotient.surjective x
    rw [hJ]
    exact hjpos _
  intro N
  induction N with
  | zero =>
      intro w hw
      have hwc : Continuous w := Complex.continuous_re.comp hw.continuous
      obtain ⟨K,hK,hb⟩ := (isCompact_univ.image hwc).isBounded.exists_pos_norm_le
      refine ⟨K,hK.le,fun u hu B hB hb₀ k hk x => ?_⟩
      obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
      change |w (displacementMap D.ψ x)*u (displacementMap D.ψ x)| ≤ K*B
      rw [abs_mul]
      have hw₀ := hb (w (displacementMap D.ψ x)) (mem_image_of_mem _ (mem_univ _))
      rw [Real.norm_eq_abs] at hw₀
      exact mul_le_mul hw₀ (hb₀ 0 le_rfl _) (abs_nonneg _) hK.le
  | succ N ih =>
      intro w hw
      let w₀ := realCoordinateDeriv 0 w/J
      let w₁ := w/J
      have hw₀ : SmoothPeriodicScalar (fun x => (w₀ x : ℂ)) :=
        real_axial_div_smooth (real_axialDeriv_smooth hw) hJs hJpos
      have hw₁ : SmoothPeriodicScalar (fun x => (w₁ x : ℂ)) := real_axial_div_smooth hw hJs hJpos
      obtain ⟨K,hK,hbase⟩ := ih w hw
      obtain ⟨K₀,hK₀,hbase₀⟩ := ih w₀ hw₀
      obtain ⟨K₁,hK₁,hbase₁⟩ := ih w₁ hw₁
      refine ⟨K+(K₀+K₁),by positivity,fun u hu B hB hb k hk x => ?_⟩
      have hb₀ : AxialDerivativesBounded N B u := fun l hl y => hb l (hl.trans (Nat.le_succ _)) y
      have hb₁ : AxialDerivativesBounded N B (realCoordinateDeriv 0 u) := by
        intro l hl y
        rw [← Function.iterate_succ_apply]
        exact hb (l+1) (Nat.succ_le_succ hl) y
      rcases lt_or_eq_of_le hk with h | rfl
      · exact (hbase u hu hB hb₀ k (Nat.le_of_lt_succ h) x).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (add_nonneg hK₀ hK₁)) hB)
      · rw [Function.iterate_succ_apply,axialOpticalWeightedPullback_deriv D hJ hjpos w u hw hu,
          real_axialDeriv_iterate_add
            (axialOpticalWeightedPullback_smooth D.ψ D.smooth_inverse w₀ u hw₀ hu)
            (axialOpticalWeightedPullback_smooth D.ψ D.smooth_inverse w₁ (realCoordinateDeriv 0 u)
              hw₁ (real_axialDeriv_smooth hu))]
        refine (abs_add_le _ _).trans ?_
        calc
          _ ≤ K₀*B+K₁*B := add_le_add (hbase₀ u hu hB hb₀ N le_rfl x)
            (hbase₁ (realCoordinateDeriv 0 u) (real_axialDeriv_smooth hu) hB hb₁ N le_rfl x)
          _ = (K₀+K₁)*B := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK) hB

/-- Apply the fixed-chart estimate to the physical principal coefficient.
The same bound applies to the transported difference from the reference. -/
theorem axialOpticalTransportedProfile_axialDerivativesBounded
    {j : ℝ → ℝ} {C : AxialOpticalChart j} {J : Cell → ℝ}
    (D : AxialOpticalDisplacement C J)
    (hJ : ∀ x : Phase, J (torusProjection x) = j (x 0)) (hjpos : ∀ t, 0 < j t)
    (hJs : SmoothPeriodicScalar (fun x => (J x : ℂ))) (N : ℕ) :
    ∃ K ≥ 0, ∀ (u : Cell → ℝ), SmoothPeriodicScalar (fun x => (u x : ℂ)) →
      ∀ {B : ℝ}, 0 ≤ B → AxialDerivativesBounded N B u →
        AxialDerivativesBounded N (K*B) (axialOpticalTransportedProfile D.ψ J u) := by
  have hw : SmoothPeriodicScalar (fun x => ((J x)^2 : ℝ)) :=
    Complex.ofRealCLM.contDiff.comp ((real_axial_lift_smooth hJs).pow 2)
  exact axialOpticalWeightedPullback_axialDerivativesBounded D hJ hjpos hJs N (fun x => (J x)^2) hw

end PeriodicAcoustic.Class39

