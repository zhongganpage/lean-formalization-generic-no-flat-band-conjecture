import PeriodicAcoustic.Class37SmoothSameSign
import PeriodicAcoustic.Class37AxialWeightedMass
import PeriodicAcoustic.Class37AxialLagEnvelope

/-! Passage from finite axial windows to the full weighted physical
one-sign anticommutator for a smooth multiplier. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators InnerProductSpace Topology

namespace PeriodicAcoustic.Class37

open Class43

attribute [local instance] circleHaarMeasureSpace

private theorem finiteAxialWeightedMass_eq_axialMomentumMass (u : formGraph 0) (J : Finset ℤ)
    (hu : AxialL2SupportedOn (J : Set ℤ) (formGraphValue 0 u)) :
    finiteAxialWeightedMass J (formGraphValue 0 u) = axialMomentumMass u := by
  rw [axialMomentumMass_eq_finiteLabelSum_of_support u J hu,finiteAxialWeightedMass]
  apply Finset.sum_congr rfl
  intro r _
  simp only [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow,Real.sq_sqrt (abs_nonneg _)]

/-- Full form-domain extension with the same weighted estimate as on a
finite axial window. -/
theorem axial_anticommutator_lower_of_lag_envelope
    (T : CellL2 →L[ℂ] CellL2) {a : ℝ} (hFloor : ∀ f : CellL2, a*‖f‖^2 ≤ (inner ℂ f (T f)).re)
    (e : ℤ → ℝ) (he : ∀ j, 0 ≤ e j) (hMoment : Summable (fun j : ℤ => |(j : ℝ)|^2*e j))
    (hT : ∀ (r m : ℤ) {f g : CellL2}, AxialL2SupportedOn ({r} : Set ℤ) f →
      AxialL2SupportedOn ({m} : Set ℤ) g → ‖inner ℂ f (T g)‖ ≤ e (r-m)*‖f‖*‖g‖)
    {N : ℕ} (σ : ℝ) {S : Set ℤ} (houter : ∀ r ∈ S, N+1 ≤ r.natAbs)
    (hsign : ∀ r ∈ S, σ*axialLabelMomentum r = |axialLabelMomentum r|)
    {u : formGraph 0} (hu : AxialL2SupportedOn S (formGraphValue 0 u)) :
    (2*a-axialSameSignError N e)*axialMomentumMass u ≤ σ*axialAnticommutatorValue T u := by
  classical
  have hfinite (K : ℕ) :
      (2*a-axialSameSignError N e)*axialMomentumMass (axialBandGraphProjection K u) ≤
        σ*axialAnticommutatorValue T (axialBandGraphProjection K u) := by
    let J := (Finset.Icc (-(K : ℤ)) (K : ℤ)).filter (· ∈ S)
    have hJ (r : ℤ) : r ∈ J ↔ r ∈ Set.Icc (-(K : ℤ)) (K : ℤ) ∩ S := by simp [J]
    have hSupp : AxialL2SupportedOn (J : Set ℤ) (formGraphValue 0 (axialBandGraphProjection K u)) := by
      intro n hn
      exact axialBandGraphProjection_axialSupport_inter K hu n (fun h => hn ((hJ _).mpr h))
    rw [← finiteAxialWeightedMass_eq_axialMomentumMass _ J hSupp]
    exact finite_axial_anticommutator_lower_of_lag_envelope T hFloor e he hMoment hT σ J
      (fun r hr => houter r ((hJ r).mp hr).2) (fun r hr => hsign r ((hJ r).mp hr).2) hSupp
  exact le_of_tendsto_of_tendsto (tendsto_const_nhds.mul (tendsto_axialMomentumMass_bandProjection u))
    (tendsto_const_nhds.mul ((continuous_axialAnticommutatorValue T).continuousAt.tendsto.comp
      (tendsto_axialBandGraphProjection u))) (Eventually.of_forall hfinite)

/-- A pointwise lower bound for the material gives the corresponding
physical multiplication form bound. -/
theorem axialProfileMultiplier_floor_of_pointwise {α : Cell → ℝ} (hα : Continuous α)
    {a : ℝ} (ha : ∀ x, a ≤ α x) (f : CellL2) :
    a*‖f‖^2 ≤ (inner ℂ f (axialProfileMultiplier α hα f)).re := by
  let hp := continuous_boundedPotential hα
  have he : axialProfileMultiplier α hα f = potentialOperator α hp f := by
    apply Lp.ext
    filter_upwards [fieldEntryCLM_ae (fun x _ _ => α x) (continuous_boundedField (fun _ _ => hα)) 0 0 f,
      potentialOperator_ae α hp f] with x h₁ h₂
    exact h₁.trans h₂.symm
  rw [he]
  let hconst := continuous_boundedPotential (continuous_const : Continuous fun _ : Cell => a)
  rw [(potentialOperator_re_eq_weighted_integral α hp f).2,← mass_eq_norm,mass_fourierCoeff,← integral_const_mul]
  exact integral_mono_ae (potentialOperator_re_eq_weighted_integral _ hconst f).1
    (potentialOperator_re_eq_weighted_integral α hp f).1
    (Eventually.of_forall fun x => mul_le_mul_of_nonneg_right (ha x) (sq_nonneg _))

/-- The physical one-sign lower bound for every positive smooth axial
profile, with its actual quadratic-moment lag envelope. -/
theorem smooth_axial_anticommutator_lower_of_support {α : Cell → ℝ} (hα : Continuous α)
    (hs : SmoothPeriodicScalar (fun x => (α x : ℂ))) {a : ℝ} (ha : ∀ x, a ≤ α x)
    {N : ℕ} (σ : ℝ) {S : Set ℤ} (houter : ∀ r ∈ S, N+1 ≤ r.natAbs)
    (hsign : ∀ r ∈ S, σ*axialLabelMomentum r = |axialLabelMomentum r|)
    {u : formGraph 0} (hu : AxialL2SupportedOn S (formGraphValue 0 u)) :
    (2*a-axialSameSignError N (axialLagEnvelope α))*axialMomentumMass u ≤
      σ*axialAnticommutatorValue (axialProfileMultiplier α hα) u :=
  axial_anticommutator_lower_of_lag_envelope (axialProfileMultiplier α hα)
    (axialProfileMultiplier_floor_of_pointwise hα ha) (axialLagEnvelope α)
    (axialLagEnvelope_nonneg α) (summable_axialLagEnvelope_moment α hs 2)
    (fun r m {f g} h₁ h₂ =>
      axialProfileMultiplier_inner_le_axialLagEnvelope α hα hs r m (f := f) (g := g) h₁ h₂)
    σ houter hsign hu

end PeriodicAcoustic.Class37
