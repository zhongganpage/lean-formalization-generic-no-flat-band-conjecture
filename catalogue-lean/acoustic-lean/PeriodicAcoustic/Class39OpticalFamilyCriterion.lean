import PeriodicAcoustic.Class39PhysicalCriterion
import PeriodicAcoustic.Class39PotentialLagEnvelope
import PeriodicAcoustic.Class39WeakCrossing
import PeriodicAcoustic.UniformBoundedPotentialAxial

/-! The physical Class 39 criterion on a family in optical coordinates,
with derivative bounds and the literal coefficient and potential split. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators Classical InnerProductSpace Topology

namespace PeriodicAcoustic.Class39

open Class31 Class35 Class37 Class38 Class43

attribute [local instance] circleHaarMeasureSpace

theorem axialProfileMultiplier_isSelfAdjoint (α : Cell → ℝ) (hα : Continuous α) :
    IsSelfAdjoint (axialProfileMultiplier α hα) := by
  let hP := continuous_boundedPotential hα
  have he : axialProfileMultiplier α hα = potentialOperator α hP := by
    ext1 f
    apply Lp.ext
    filter_upwards [fieldEntryCLM_ae (fun x _ _ => α x) (continuous_boundedField (fun _ _ => hα)) 0 0 f,
      potentialOperator_ae α hP f] with x hx hy
    exact hx.trans hy.symm
  rw [he]
  exact potentialOperator_isSelfAdjoint α hP

set_option maxHeartbeats 1200000 in
theorem eventually_exists_realOmission_of_opticalCoefficients
    {ι : Type*} (l : Filter ι)
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hC : ∀ x : TransversePhase, c₀*(x 0^2+x 1^2) ≤ transverseQuadratic C x)
    (α d U : ι → Cell → ℝ)
    (hαs : ∀ j, SmoothPeriodicScalar (fun x => (α j x : ℂ)))
    (hds : ∀ j, SmoothPeriodicScalar (fun x => (d j x : ℂ)))
    (hUs : ∀ j, SmoothPeriodicScalar (fun x => (U j x : ℂ)))
    {a a₀ A A₁ A₄ D₀ D₄ U₀ U₂ : ℝ} (ha : 0 < a) (ha₀ : 0 < a₀)
    (hA : 0 ≤ A) (hA₁ : 0 ≤ A₁) (hA₄ : 0 ≤ A₄) (hD₀ : 0 ≤ D₀) (hU₀ : 0 ≤ U₀)
    (hSplit : ∀ j x, α j x = a₀+d j x)
    (hFloor : ∀ j x, a ≤ α j x) (hCap : ∀ j x, |α j x| ≤ A)
    (hα₁ : ∀ j x, ‖scalarMomentum 0 (fun y => (α j y : ℂ)) x‖ ≤ A₁)
    (hα₄ : ∀ j x, ‖((scalarMomentum 0)^[4] (fun y => (α j y : ℂ))) x‖ ≤ A₄)
    (hdSup : ∀ j x, |d j x| ≤ D₀)
    (hd₄ : ∀ j x, ‖((scalarMomentum 0)^[4] (fun y => (d j y : ℂ))) x‖ ≤ D₄)
    (hUSup : ∀ j x, |U j x| ≤ U₀)
    (hU₂ : ∀ j x, ‖((scalarMomentum 0)^[2] (fun y => (U j y : ℂ))) x‖ ≤ U₂)
    (hdFourier : ∀ n : Index, Tendsto (fun j => mFourierCoeff (fun x => (d j x : ℂ)) n) l (𝓝 0))
    (hUFourier : ∀ n : Index, Tendsto (fun j => mFourierCoeff (fun x => (U j x : ℂ)) n) l (𝓝 0))
    (W₀ V : CellL2 →L[ℂ] CellL2) (hW₀ : IsSelfAdjoint W₀) (hV : IsSelfAdjoint V)
    (hVrow : ∀ m f, axialL2Projection m (V f) = V (axialL2Projection m f)) :
    let Uop (j : ι) := axialProfileMultiplier (U j) (Complex.continuous_re.comp (hUs j).continuous)
    ∀ᶠ j in l, ∀ E : ℝ, ∃ k : Phase,
      ¬ PresentWithPotential (stationaryField (α j) (fun _ => C) 0) ((W₀+Uop j)+V) k E := by
  let hα (j : ι) : Continuous (α j) := Complex.continuous_re.comp (hαs j).continuous
  let hd (j : ι) : Continuous (d j) := Complex.continuous_re.comp (hds j).continuous
  let hU (j : ι) : Continuous (U j) := Complex.continuous_re.comp (hUs j).continuous
  let Uop (j : ι) := axialProfileMultiplier (U j) (hU j)
  let W (j : ι) := W₀+Uop j
  let e := axialDerivativeEnvelope A A₄
  have he := axialDerivativeEnvelope_nonneg hA hA₄
  have he₂ := summable_axialDerivativeEnvelope_moment hA hA₄ (p := 2) le_rfl
  have hLag (j : ι) (r m : ℤ) {v u : CellL2} (hv : AxialL2SupportedOn {r} v)
      (hu : AxialL2SupportedOn {m} u) :
      ‖inner ℂ v (axialProfileMultiplier (α j) (hα j) u)‖ ≤ e (r-m)*‖v‖*‖u‖ :=
    axialProfileMultiplier_inner_le_axialDerivativeEnvelope (α j) (hα j) (hαs j) (hCap j) (hα₄ j) r m hv hu
  obtain ⟨N,hN,hRadius⟩ := (eventually_halfShiftReferenceCutoff e ha A a₀).exists
  obtain ⟨τ,hτ,hτQ⟩ := exists_halfShift_height_for_bounded_correction ha₀ (norm_nonneg W₀)
  let s := (Real.pi:ℂ)+(τ:ℂ)*Complex.I
  let Ω (j : ι) := class39OmittedBlocks s (axialProfileMultiplier (d j) (hd j)) (Uop j)
  let q := class39OmittedLagBudget N s (axialDerivativeEnvelope D₀ D₄) (axialPotentialLagEnvelope U₀ U₂)
  have hlagData (j : ι) := class39OmittedBlocks_lag_data N s (d j) (U j) (hd j) (hU j)
    (hds j) (hUs j) (hdSup j) (hd₄ j) (hUSup j) (hU₂ j)
  by_cases hi : Nonempty ι
  · let j₀ := Classical.choice hi
    have hq : ∀ k, 0 ≤ q k := (hlagData j₀).1
    have hqsum : Summable q := (hlagData j₀).2.1
    have hΩ (j : ι) := (hlagData j).2.2
    have hW (j : ι) : IsSelfAdjoint (W j) := hW₀.add (axialProfileMultiplier_isSelfAdjoint (U j) (hU j))
    have hWcap (j : ι) : ‖W j‖ ≤ ‖W₀‖+U₀ := (norm_add_le _ _).trans
      (add_le_add le_rfl (axialProfileMultiplier_opNorm_le_cap (U j) (hU j) hU₀ (hUSup j)))
    let hOut (j : ι) := continuous_boundedField
      (stationaryField_continuous (α j) (fun _ => C) 0 (hα j) (fun _ _ => continuous_const))
    let hIn := continuous_boundedField
      (stationaryField_continuous (fun _ => a₀) (fun _ => C) 0 continuous_const (fun _ _ => continuous_const))
    let hB := continuous_boundedField
      (stationaryField_continuous 0 (fun _ => C) 0 continuous_const (fun _ _ => continuous_const))
    let Q₀ := omittedReferencePotential N W₀
    refine eventually_exists_realOmission_of_preparedFamily l C hCsym hc₀ hC α hα hαs
      ha ha₀ hA₁ hFloor hCap hα₁ e he he₂ hLag N hN hRadius hOut hIn hB W V hW hV
      (add_nonneg (norm_nonneg _) hU₀) hWcap hτ d U hd hU hD₀ hU₀ hdSup hUSup hdFourier hUFourier
      q hq hqsum (fun _ => Q₀) (fun j => hΩ j) (fun _ => hτQ _ (norm_omittedReferencePotential_le N W₀)) ?_
    intro j E b v u
    have hSummable : Summable (omittedAxialLag N (Ω j)) :=
      (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun k => omittedAxialLag_opNorm_le N (Ω j) k (hq k) (hΩ j k)) hqsum).of_norm
    have h := halfShiftPhysicalCrossing N (α j) (d j) a₀ (hα j) (hd j) (hSplit j)
      (fun _ => C) (fun _ => hCsym) b (hOut j) hIn hB E τ W₀ (Uop j) V hVrow hSummable
    dsimp only [W] at h ⊢
    conv_lhs => rw [h]
    simp only [add_apply,inner_add_right,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]
    rfl
  · have hIsEmpty : IsEmpty ι := not_nonempty_iff.mp hi
    exact Eventually.of_forall (fun j => (hIsEmpty.false j).elim)

end PeriodicAcoustic.Class39
