import PeriodicAcoustic.Class39RepetitionChartConvergence
import PeriodicAcoustic.Class39RepetitionProfile
import PeriodicAcoustic.Class39TransverseCoordinateMeasure

/-! The literal repeated physical profile after a fixed smooth transverse
coordinate change satisfies the ordinary modal `C¹` hypothesis. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped ContDiff Topology

namespace PeriodicAcoustic.Class39

open Class37 Class43
attribute [local instance] circleHaarMeasureSpace

private theorem axialProfile_axialCirclePoint_repetition (a : ℝ → ℝ) (ha : Function.Periodic a 1)
    (t : ℝ) (y : TransverseCell) : axialProfile a (axialCirclePoint (t : UnitAddCircle) y) = a t := by
  obtain ⟨x,hx⟩ := torusProjection_quotient.surjective (axialCirclePoint (t : UnitAddCircle) y)
  let z : Phase := Fin.cases t (fun i => x i.succ)
  have hz : torusProjection z = axialCirclePoint (t : UnitAddCircle) y := by
    funext i
    refine Fin.cases rfl (fun i => ?_) i
    exact congrFun hx i.succ
  rw [← hz,axialProfile_lift a ha]
  rfl

/-- A fixed smooth transverse chart preserves the axial derivative budget,
at every finite order, for the repeated profile. -/
theorem axialDerivativesBounded_transverseTransportedRepetition
    (ζ : Fin 2 → TransverseCell → ℝ) {N : ℕ} {B : ℝ} {α : Cell → ℝ}
    (hα : AxialDerivativesBounded N B α) (j : ℕ) :
    AxialDerivativesBounded N B (transverseTransportedAxialProfile ζ (α ∘ transverseCoverCell j)) := by
  have hd (f : Cell → ℝ) : realCoordinateDeriv 0 (transverseTransportedAxialProfile ζ f) =
      transverseTransportedAxialProfile ζ (realCoordinateDeriv 0 f) := by
    funext x
    simp only [realCoordinateDeriv,transverseTransportedAxialProfile,Function.comp_apply,
      transverseProductDisplacement_axial_translate]
  have hi (n : ℕ) (f : Cell → ℝ) : (realCoordinateDeriv 0)^[n] (transverseTransportedAxialProfile ζ f) =
      transverseTransportedAxialProfile ζ ((realCoordinateDeriv 0)^[n] f) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,hd]
  intro n hn x
  rw [hi]
  exact axialDerivativesBounded_transverseCoverCell hα j n hn
    (displacementMap (transverseProductDisplacement ζ) x)

/-- At any fixed new-coordinate Fourier mode, both the coefficient and its
first actual axial derivative converge uniformly to zero after subtracting
the original transverse Haar reference. -/
theorem transverseTransportedRepetition_modes_C1
    (η ζ : Fin 2 → TransverseCell → ℝ)
    (hη : ∀ j, ContDiff ℝ ∞ (η j ∘ transverseTorusProjection))
    (hζ : ∀ j, ContDiff ℝ ∞ (ζ j ∘ transverseTorusProjection))
    (hl : Function.LeftInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (hr : Function.RightInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (α : Cell → ℝ) (hα : SmoothPeriodicScalar (fun x => (α x : ℂ))) (q : TransverseIndex) :
    let a₀ := transverseHaarReference α
    let β (j : ℕ) := transverseTransportedAxialProfile ζ (α ∘ transverseCoverCell j) - axialProfile a₀
    TendstoUniformly (fun j (t : ℝ) => opticalTransverseSliceCoeff (β j) (t : UnitAddCircle) q) 0 atTop ∧
      TendstoUniformly (fun j (s : ℝ) =>
        deriv (fun t : ℝ => opticalTransverseSliceCoeff (β j) (t : UnitAddCircle) q) s) 0 atTop := by
  let a₀ := transverseHaarReference α
  let β (j : ℕ) := transverseTransportedAxialProfile ζ (α ∘ transverseCoverCell j) - axialProfile a₀
  let Φ := transverseDisplacementMap η
  let Ψ := transverseDisplacementMap ζ
  let ρ : C(TransverseCell, ℂ) := ⟨fun y => ((|Matrix.det (transverseDisplacementMatrix η y)| : ℝ) : ℂ),
    Complex.continuous_ofReal.comp (transverseDisplacementJacobian_continuous η hη)⟩
  let A (t : ℝ) (y : TransverseCell) := (α (axialCirclePoint (t : UnitAddCircle) y) : ℂ)
  let D (t : ℝ) (y : TransverseCell) := (realCoordinateDeriv 0 α (axialCirclePoint (t : UnitAddCircle) y) : ℂ)
  have hD : SmoothPeriodicScalar (fun x => (realCoordinateDeriv 0 α x : ℂ)) :=
    coordinateDeriv_ofReal α hα 0 ▸ hα.coordinateDerivative 0
  let F (t : ℝ) : C(TransverseCell, ℂ) := ⟨A t,hα.continuous.comp (continuous_axialCirclePoint_right _)⟩
  let F' (t : ℝ) : C(TransverseCell, ℂ) := ⟨D t,hD.continuous.comp (continuous_axialCirclePoint_right _)⟩
  obtain ⟨B,hB,hBounds⟩ := exists_axialDerivativesBounded_of_smooth hα 1
  have hF (t : ℝ) (y : TransverseCell) : ‖F t y‖ ≤ B := by
    change ‖A t y‖ ≤ B
    simpa only [A,Complex.norm_real,Real.norm_eq_abs,Function.iterate_zero_apply] using
      hBounds 0 (Nat.zero_le _) (axialCirclePoint (t : UnitAddCircle) y)
  have hF' (t : ℝ) (y : TransverseCell) : ‖F' t y‖ ≤ B := by
    change ‖D t y‖ ≤ B
    simpa only [D,Complex.norm_real,Real.norm_eq_abs,Function.iterate_one] using
      hBounds 1 le_rfl (axialCirclePoint (t : UnitAddCircle) y)
  have hfd (t : ℝ) (y : TransverseCell) : HasDerivAt (fun s : ℝ => F s y) (F' t y) t :=
    (axialCirclePoint_hasDerivAt_repetition hα t y).ofReal_comp
  have hsub (g : C(TransverseCell, ℂ)) : (∫ y, g (Ψ y)) = ∫ y, ρ y * g y :=
    integral_comp_inverse_transverseDisplacementMap η ζ hη hζ hl hr g g.continuous
  have hu := chartWeightedRepetition_uniform_C1 Φ Ψ (transverseDisplacementMap_continuous η hη)
    (transverseDisplacementMap_continuous ζ hζ) (transverseDisplacementMap_leftInverse ζ η hr) ρ
    (mFourier (-q)) hsub F F' hB hB hF hF' hfd
  have he (j : ℕ) (t : ℝ) : opticalTransverseSliceCoeff (β j) (t : UnitAddCircle) q =
      ∫ y, mFourier (-q) y * (F t (j • Ψ y) - ∫ x, F t x) := by
    unfold opticalTransverseSliceCoeff
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro y
    have hmean : (∫ x, F t x) = (a₀ t : ℂ) := integral_ofReal
    rw [hmean]
    simp only [β,Pi.sub_apply,Complex.ofReal_sub,transverseTransportedAxialProfile,Function.comp_apply,
      displacementMap_transverseProduct_axialCirclePoint,transverseCoverCell_axialCirclePoint,
      axialProfile_axialCirclePoint_repetition a₀ (transverseHaarReference_periodic α)]
    rfl
  change TendstoUniformly (fun j (t : ℝ) => opticalTransverseSliceCoeff (β j) (t : UnitAddCircle) q) 0 atTop ∧
    TendstoUniformly (fun j (s : ℝ) =>
      deriv (fun t : ℝ => opticalTransverseSliceCoeff (β j) (t : UnitAddCircle) q) s) 0 atTop
  simp_rw [he]
  exact hu

end PeriodicAcoustic.Class39
