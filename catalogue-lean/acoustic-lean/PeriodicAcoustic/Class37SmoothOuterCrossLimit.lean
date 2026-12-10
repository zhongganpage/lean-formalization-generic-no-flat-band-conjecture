import PeriodicAcoustic.Class37SmoothOuterSignedForm
import PeriodicAcoustic.Class37AxialLagEnvelope
import PeriodicAcoustic.Class37AxialWeightedMass

/-! The first-moment bound for the opposite-sign axial weak form holds on
the full graph by axial band convergence. Smooth profiles have the
required summable envelope without a transverse-frequency cutoff. -/

noncomputable section

open Filter Set UnitAddTorus
open scoped BigOperators InnerProductSpace Topology

namespace PeriodicAcoustic.Class37

open Class43

attribute [local instance] circleHaarMeasureSpace

theorem finiteAxialWeightedMass_eq_axialMomentumMass (J : Finset ℤ) {v : formGraph 0}
    (hv : AxialL2SupportedOn (J : Set ℤ) (formGraphValue 0 v)) :
    finiteAxialWeightedMass J (formGraphValue 0 v) = axialMomentumMass v := by
  rw [axialMomentumMass_eq_finiteLabelSum_of_support v J hv,finiteAxialWeightedMass]
  apply Finset.sum_congr rfl
  intro r _
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow,Real.sq_sqrt (abs_nonneg _)]

private theorem natAbs_ge_of_posOuter {N : ℕ} {r : ℤ} (hr : (N : ℤ) < r) : N+1 ≤ r.natAbs := by
  have h : (N : ℤ)+1 ≤ |r| := by rw [abs_of_pos (by omega)]; omega
  rw [← Int.natCast_natAbs] at h
  exact_mod_cast h

private theorem natAbs_ge_of_negOuter {N : ℕ} {r : ℤ} (hr : r < -(N : ℤ)) : N+1 ≤ r.natAbs := by
  have h : (N : ℤ)+1 ≤ |r| := by rw [abs_of_neg (by omega)]; omega
  rw [← Int.natCast_natAbs] at h
  exact_mod_cast h

/-- The full weak graph opposite-sign bound for any summable lag envelope. -/
theorem axialRealCrossForm_le_of_lagEnvelope {T : CellL2 →L[ℂ] CellL2} (e : ℤ → ℝ) (he : ∀ j, 0 ≤ e j)
    (hT : ∀ (r m : ℤ) {f g : CellL2}, AxialL2SupportedOn ({r} : Set ℤ) f →
      AxialL2SupportedOn ({m} : Set ℤ) g → ‖inner ℂ f (T g)‖ ≤ e (r-m)*‖f‖*‖g‖)
    {N : ℕ} {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ : τ ≤ (N : ℝ)+1)
    (hMoment : Summable (axialOuterCrossEnvelope N e)) {v u : formGraph 0}
    (hv : AxialL2SupportedOn (Ioi (N : ℤ)) (formGraphValue 0 v))
    (hu : AxialL2SupportedOn (Iio (-(N : ℤ))) (formGraphValue 0 u)) :
    ‖axialRealCrossForm T τ v u‖ ≤ (∑' j, axialOuterCrossEnvelope N e j)*(axialMomentumMass v+axialMomentumMass u)/2 := by
  let Q (L : ℕ) (w : formGraph 0) := axialBandGraphProjection L w
  let C := ∑' j, axialOuterCrossEnvelope N e j
  have hCut (L : ℕ) : ‖axialRealCrossForm T τ (Q L v) (Q L u)‖ ≤
      C*(axialMomentumMass (Q L v)+axialMomentumMass (Q L u))/2 := by
    let J := (Finset.Icc (-(L : ℤ)) (L : ℤ)).filter fun r : ℤ => (N : ℤ) < r
    let K := (Finset.Icc (-(L : ℤ)) (L : ℤ)).filter fun m : ℤ => m < -(N : ℤ)
    have hJ (r : ℤ) : r ∈ J ↔ r ∈ Icc (-(L : ℤ)) (L : ℤ) ∩ Ioi (N : ℤ) := by simp [J]
    have hK (m : ℤ) : m ∈ K ↔ m ∈ Icc (-(L : ℤ)) (L : ℤ) ∩ Iio (-(N : ℤ)) := by simp [K]
    have hvs : AxialL2SupportedOn (J : Set ℤ) (formGraphValue 0 (Q L v)) := by
      intro n hn
      exact axialBandGraphProjection_axialSupport_inter L hv n (fun h => hn ((hJ _).mpr h))
    have hus : AxialL2SupportedOn (K : Set ℤ) (formGraphValue 0 (Q L u)) := by
      intro n hn
      exact axialBandGraphProjection_axialSupport_inter L hu n (fun h => hn ((hK _).mpr h))
    have hOpp (r : ℤ) (hr : r ∈ J) (m : ℤ) (hm : m ∈ K) : (r < 0 ∧ 0 < m) ∨ (m < 0 ∧ 0 < r) := by
      have hp : (N : ℤ) < r := ((hJ r).mp hr).2
      have hn : m < -(N : ℤ) := ((hK m).mp hm).2
      exact Or.inr ⟨by omega,by omega⟩
    simpa only [finiteAxialWeightedMass_eq_axialMomentumMass J hvs,
      finiteAxialWeightedMass_eq_axialMomentumMass K hus] using
      finite_axialRealCrossForm_le e he hT hτ₀ hτ hMoment J K
        (fun r hr => natAbs_ge_of_posOuter ((hJ r).mp hr).2)
        (fun m hm => natAbs_ge_of_negOuter ((hK m).mp hm).2) hOpp hvs hus
  have hVal (w : formGraph 0) : Tendsto (fun L => formGraphValue 0 (Q L w)) atTop (𝓝 (formGraphValue 0 w)) :=
    (formGraphValue 0).continuous.continuousAt.tendsto.comp (tendsto_axialBandGraphProjection w)
  have hGrad (w : formGraph 0) : Tendsto (fun L => formGraphGrad 0 0 (Q L w)) atTop (𝓝 (formGraphGrad 0 0 w)) :=
    (formGraphGrad 0 0).continuous.continuousAt.tendsto.comp (tendsto_axialBandGraphProjection w)
  have hConv : Tendsto (fun L => ‖axialRealCrossForm T τ (Q L v) (Q L u)‖) atTop (𝓝 ‖axialRealCrossForm T τ v u‖) := by
    unfold axialRealCrossForm
    exact (((hGrad v).inner (T.continuous.continuousAt.tendsto.comp (hGrad u))).sub
      (tendsto_const_nhds.mul ((hVal v).inner (T.continuous.continuousAt.tendsto.comp (hVal u))))).norm
  have hMass : Tendsto (fun L => C*(axialMomentumMass (Q L v)+axialMomentumMass (Q L u))/2) atTop
      (𝓝 (C*(axialMomentumMass v+axialMomentumMass u)/2)) :=
    (tendsto_const_nhds.mul ((tendsto_axialMomentumMass_bandProjection v).add
      (tendsto_axialMomentumMass_bandProjection u))).div_const (2 : ℝ)
  exact le_of_tendsto_of_tendsto hConv hMass (Eventually.of_forall hCut)

/-- Smooth real axial profiles supply the entire opposite-sign weak form
estimate on physical graph vectors, with a budget vanishing as `N` grows. -/
theorem smooth_axialRealCrossForm_le (α : Cell → ℝ) (hα : Continuous α)
    (hs : SmoothPeriodicScalar (fun x => (α x : ℂ))) {N : ℕ} {τ : ℝ}
    (hτ₀ : 0 ≤ τ) (hτ : τ ≤ (N : ℝ)+1) {v u : formGraph 0}
    (hv : AxialL2SupportedOn (Ioi (N : ℤ)) (formGraphValue 0 v))
    (hu : AxialL2SupportedOn (Iio (-(N : ℤ))) (formGraphValue 0 u)) :
    ‖axialRealCrossForm (axialProfileMultiplier α hα) τ v u‖ ≤
      (∑' j, axialOuterCrossEnvelope N (axialLagEnvelope α) j)*(axialMomentumMass v+axialMomentumMass u)/2 := by
  have hMom : Summable fun j : ℤ => |(j : ℝ)| * axialLagEnvelope α j := by
    simpa only [pow_one] using summable_axialLagEnvelope_moment α hs 1
  exact axialRealCrossForm_le_of_lagEnvelope (axialLagEnvelope α) (axialLagEnvelope_nonneg α)
    (fun r m => axialProfileMultiplier_inner_le_axialLagEnvelope α hα hs r m) hτ₀ hτ
    (summable_axialOuterCrossEnvelope (axialLagEnvelope α) (axialLagEnvelope_nonneg α) hMom N) hv hu

/-- The weighted momentum mass separates exactly between opposite outer signs. -/
theorem axialMomentumMass_outer_parts_add {N : ℕ} {u : formGraph 0}
    (hu : axialBandGraphProjection N u = 0) :
    axialMomentumMass u = axialMomentumMass (positiveAxialPart u)+axialMomentumMass (negativeAxialPart u) := by
  let v := positiveAxialPart u
  let w := negativeAxialPart u
  change axialMomentumMass u = axialMomentumMass v+axialMomentumMass w
  unfold axialMomentumMass
  rw [← (summable_axialMomentumMass v).tsum_add (summable_axialMomentumMass w)]
  apply tsum_congr
  intro n
  have h := congrArg (fun x : formGraph 0 => mFourierCoeff (formGraphValue 0 x) n)
    (positive_negative_axialParts_sum hu)
  change mFourierCoeff (formGraphValue 0 (v+w)) n = _ at h
  rw [map_add,← coefficientCLM_apply,map_add,coefficientCLM_apply,coefficientCLM_apply] at h
  by_cases hp : n 0 ∈ Ioi (N : ℤ)
  · have hn : n 0 ∉ Iio (-(N : ℤ)) := by
      intro hn
      change (N : ℤ) < n 0 at hp
      change n 0 < -(N : ℤ) at hn
      omega
    have hz : mFourierCoeff (formGraphValue 0 w) n = 0 := negativeAxialPart_outerSupport hu n hn
    rw [hz,add_zero] at h
    simp [← h,hz]
  · have hz : mFourierCoeff (formGraphValue 0 v) n = 0 := positiveAxialPart_outerSupport hu n hp
    rw [hz,zero_add] at h
    simp [← h,hz]

/-- The quantitative outer lower bound holds directly on the kernel of
the physical central projector. -/
theorem axialMomentumMass_lower_of_axialBandGraphProjection_eq_zero {N : ℕ} {u : formGraph 0}
    (hu : axialBandGraphProjection N u = 0) :
    (2*Real.pi*((N : ℝ)+1))*‖formGraphValue 0 u‖^2 ≤ axialMomentumMass u := by
  apply outer_axialMomentumMass_lower
  intro n hn
  have hmem : n 0 ∈ Icc (-(N : ℤ)) (N : ℤ) := not_not.mp hn
  have h := axialBandGraphProjection_value_coeff N u n
  rw [hu,map_zero,← coefficientCLM_apply,map_zero,ite_eq_left (abs_le.mpr hmem)] at h
  exact h.symm

end PeriodicAcoustic.Class37
