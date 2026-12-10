import PeriodicAcoustic.Class36FirstMomentBudget

/-! A fixed positive reference profile provides common positivity and
central Schur budgets for a first-moment neighborhood. -/

noncomputable section

open UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class36

open Class37

private theorem scalarMomentum_add_real (f g : Cell → ℝ)
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ)))
    (hg : SmoothPeriodicScalar (fun x => (g x : ℂ))) (x : Cell) :
    scalarMomentum 0 (fun y => ((f y + g y : ℝ) : ℂ)) x =
      scalarMomentum 0 (fun y => (f y : ℂ)) x+scalarMomentum 0 (fun y => (g y : ℂ)) x := by
  unfold scalarMomentum
  rw [← mul_add]
  congr 1
  change deriv (fun t : ℝ => ((f (x+coordinateShift 0 t)+g (x+coordinateShift 0 t) : ℝ) : ℂ)) 0 = _
  simp only [Complex.ofReal_add]
  have h := ((hf.hasDerivAt_translate x 0 0).add (hg.hasDerivAt_translate x 0 0)).deriv
  have he : ((fun t : ℝ => (f (x+coordinateShift 0 t) : ℂ)) +
      fun t : ℝ => (g (x+coordinateShift 0 t) : ℂ)) =
      fun t : ℝ => (f (x+coordinateShift 0 t) : ℂ)+(g (x+coordinateShift 0 t) : ℂ) := rfl
  rw [he,coordinateShift_zero,add_zero] at h
  exact h

/-- Choose common physical coefficient and derivative budgets before
choosing any perturbation or imaginary height. -/
theorem exists_uniform_budgets_of_small_axialSlice_firstMoment
    (α₀ : Cell → ℝ) (h₀ : SmoothPeriodicScalar (fun x => (α₀ x : ℂ)))
    {a : ℝ} (ha : 0 < a) (hfloor : ∀ x, a ≤ α₀ x) :
    ∃ A₀ A₁ : ℝ, 0 ≤ A₀ ∧ 0 ≤ A₁ ∧
      ∀ (r : Cell → ℝ) (_hr : SmoothPeriodicScalar (fun x => (r x : ℂ))) (w : ℤ → ℝ),
        (∀ j, 0 ≤ w j) →
        Summable (fun j : ℤ => (1+(j.natAbs : ℝ))*w j) →
        (∀ y j, ‖axialSliceFourierCoeff r y j‖ ≤ w j) →
        (∑' j : ℤ, (1+(j.natAbs : ℝ))*w j) ≤ min 1 (a/2) →
        SmoothPeriodicScalar (fun x => ((α₀ x+r x : ℝ) : ℂ)) ∧
        (∀ x, 0 < α₀ x+r x) ∧
        (∀ x, |α₀ x+r x| ≤ A₀) ∧
        (∀ x, ‖scalarMomentum 0 (fun y => ((α₀ y+r y : ℝ) : ℂ)) x‖ ≤ A₁) := by
  let f₀ : C(Cell,ℂ) := ⟨fun x => (α₀ x : ℂ),h₀.continuous⟩
  let D₀ : C(Cell,ℂ) := ⟨scalarMomentum 0 (fun x => (α₀ x : ℂ)),(smooth_scalarMomentum h₀ 0).continuous⟩
  refine ⟨‖f₀‖+1,‖D₀‖+2*Real.pi,by positivity,by positivity,fun r hr w hw hs hcoeff hm => ?_⟩
  have ⟨hR,hD⟩ := pointwise_budgets_of_axialSlice_firstMoment r hr w hw hs hcoeff
  have hS₁ := hm.trans (min_le_left _ _)
  have hSa := hm.trans (min_le_right _ _)
  have hReal (x : Cell) : |α₀ x| ≤ ‖f₀‖ := by
    simpa only [f₀,ContinuousMap.coe_mk,Complex.norm_real,Real.norm_eq_abs] using f₀.norm_coe_le_norm x
  refine ⟨?_,fun x => ?_,fun x => ?_,fun x => ?_⟩
  · change ContDiff ℝ ∞ (fun y : Phase => ((α₀ (torusProjection y)+r (torusProjection y) : ℝ) : ℂ))
    simp only [Complex.ofReal_add]
    exact h₀.add hr
  · have hh := (neg_le_abs (r x)).trans ((hR x).trans hSa)
    linarith only [hfloor x,hh,ha]
  · exact (abs_add_le _ _).trans (add_le_add (hReal x) ((hR x).trans hS₁))
  · rw [scalarMomentum_add_real α₀ r h₀ hr]
    refine (norm_add_le _ _).trans (add_le_add (D₀.norm_coe_le_norm x) ((hD x).trans ?_))
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hS₁ (show 0 ≤ 2*Real.pi by positivity)

end PeriodicAcoustic.Class36
