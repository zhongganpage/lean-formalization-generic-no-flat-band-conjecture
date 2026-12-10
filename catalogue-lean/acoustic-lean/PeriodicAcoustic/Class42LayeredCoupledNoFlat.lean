import PeriodicAcoustic.Class42LayeredCoupledHighEnergy

/-! The common high-energy estimate and the compact physical panel
give all-energy omission for the literal layered Class 42 family. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class42

open Class35 Class37 Class39 Class41 Class43

attribute [local instance] circleHaarMeasureSpace

/-- A large winding of arbitrary fixed amplitude preserves all-energy
omission of the positive, coupled layered reference. -/
theorem eventually_noFlatOn_layeredCoupledWinding
    (a₀ : ℝ → ℝ) (ha₀ : ContDiff ℝ ∞ a₀) (hper : Function.Periodic a₀ 1)
    (hpos : ∀ t, 0 < a₀ t)
    (a₁ B F : UnitAddCircle → ℝ)
    (ha₁ : ContDiff ℝ ∞ (fun z : ℝ => a₁ (z : UnitAddCircle)))
    (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle)))
    (hFs : ContDiff ℝ ∞ (fun z : ℝ => F (z : UnitAddCircle)))
    (ha₁pos : ∀ z, 0 < a₁ z) (hBpos : ∀ z, 0 < B z) (hFpos : ∀ z, 0 < F z)
    (slow : Cell → ℝ) (hSlow : SmoothPeriodicScalar (fun x => (slow x : ℂ)))
    (hLast : ∀ x : Cell, slow ![x 0,x 1,0] = slow x)
    (hMeanSlow : ∀ t : UnitAddCircle, (∫ u : UnitAddCircle, slow ![t,u,0]) = 0)
    (β : UnitAddTorus (Fin 4) → ℝ) (hβ : ContDiff ℝ ∞ (β ∘ fastTorusProjection))
    (hMean : ∀ x : Cell, (∫ u : UnitAddCircle, β (fastCirclePoint x u)) = 0)
    {a : ℝ} (ha : 0 < a) :
    let α := layeredCoupledSlowProfile a₀ a₁ B slow
    (∀ x, 0 < α x) →
    (∀ᶠ N : ℕ in atTop, ∀ x : Cell, a ≤ α x+β (fastCirclePoint x (N • x 1))) →
    NoFlatOn (stationaryField α (layeredTransverseMatrix B 0 F) 0) univ →
    ∀ᶠ N : ℕ in atTop, NoFlatOn (layeredOneFastWindingField α B F β N) univ := by
  intro α hαpos hFloor hBase
  have hα : SmoothPeriodicScalar (fun x => (α x : ℂ)) :=
    layeredCoupledSlowProfile_smooth a₀ ha₀ hper a₁ B ha₁ hBs slow hSlow
  obtain ⟨g,hg,hB,hF⟩ := exists_layeredTransverse_common_floor B F hBs hFs hBpos hFpos
  refine eventually_noFlatOn_layeredOneFastWinding_of_uniformHighEnergy α hα hαpos
    B F (continuous_of_smooth_circle hBs) (continuous_of_smooth_circle hFs)
    hg hB hF β hβ hMean ha hFloor hBase ?_
  obtain ⟨ε,hε,T,hE⟩ := exists_layeredCoupled_highEnergy_omission
    a₀ ha₀ hper hpos a₁ B F ha₁ hBs hFs ha₁pos hBpos hFpos slow hSlow hLast hMeanSlow
    β hβ hMean ha hFloor
  have h0 (n : ℕ) : (realCoordinateDeriv 0)^[n] (0 : Cell → ℝ) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih]
      funext x
      exact deriv_const _ _
  refine ⟨T,hE.mono fun N hN => ?_⟩
  have hz : SmoothPeriodicScalar (fun x : Cell => ((0 : Cell → ℝ) x : ℂ)) := by
    change ContDiff ℝ ∞ (fun x : Phase => ((0 : Cell → ℝ) (torusProjection x) : ℂ))
    simpa only [Pi.zero_apply,Complex.ofReal_zero] using
      (contDiff_const (c := (0:ℂ)) : ContDiff ℝ ∞ (fun _ : Phase => (0:ℂ)))
  have hzB : AxialDerivativesBounded 4 ε (0 : Cell → ℝ) := by
    intro n _ x
    rw [h0 n,Pi.zero_apply,abs_zero]
    exact hε.le
  simpa only [layeredOneFastWindingField,Pi.zero_apply,add_zero] using hN 0 hz hzB

end PeriodicAcoustic.Class42
