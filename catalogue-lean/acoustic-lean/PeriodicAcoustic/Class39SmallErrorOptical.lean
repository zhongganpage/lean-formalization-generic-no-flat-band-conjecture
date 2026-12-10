import PeriodicAcoustic.Class39OpticalFamilyCriterion
import PeriodicAcoustic.Class39OpticalMultiplier
import PeriodicAcoustic.Class39OpticalPotentialBounds
import PeriodicAcoustic.Class39OmittedPerturbation

/-! The Class 39 tolerance argument in fixed optical coordinates. The
nonvanishing error is put entirely into the bounded omitted crossing. -/

noncomputable section

open Filter Set UnitAddTorus
open scoped Classical InnerProductSpace Topology

namespace PeriodicAcoustic.Class39

open Class31 Class35 Class37 Class38 Class43

attribute [local instance] circleHaarMeasureSpace

set_option maxHeartbeats 2000000 in
/-- The radius is chosen from the common reference and axial bounds
before the perturbed family is specified. Only the principal difference
and correction of the convergent part enter phase averaging. -/
theorem exists_optical_perturbation_radius
    {ι : Type*} (l : Filter ι)
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hC : ∀ x : TransversePhase, c₀*(x 0^2+x 1^2) ≤ transverseQuadratic C x)
    {a a₀ A D U₀ : ℝ} (ha : 0 < a) (ha₀ : 0 < a₀)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hU₀ : 0 ≤ U₀)
    (d U : ι → Cell → ℝ)
    (hds : ∀ j, SmoothPeriodicScalar (fun x => (d j x : ℂ)))
    (hUs : ∀ j, SmoothPeriodicScalar (fun x => (U j x : ℂ)))
    (hd : ∀ j, AxialDerivativesBounded 4 D (d j)) (hU : ∀ j, AxialDerivativesBounded 2 U₀ (U j))
    (hdFourier : ∀ n : Index, Tendsto (fun j => mFourierCoeff (fun x => (d j x : ℂ)) n) l (𝓝 0))
    (hUFourier : ∀ n : Index, Tendsto (fun j => mFourierCoeff (fun x => (U j x : ℂ)) n) l (𝓝 0))
    (W₀ V : CellL2 →L[ℂ] CellL2) (hW₀ : IsSelfAdjoint W₀) (hV : IsSelfAdjoint V)
    (hVrow : ∀ m f, axialL2Projection m (V f) = V (axialL2Projection m f)) :
    ∃ ε > 0, ∀ (α e w : ι → Cell → ℝ)
      (_ : ∀ j, SmoothPeriodicScalar (fun x => (α j x : ℂ)))
      (_ : ∀ j, SmoothPeriodicScalar (fun x => (e j x : ℂ)))
      (hws : ∀ j, SmoothPeriodicScalar (fun x => (w j x : ℂ))),
      (∀ j x, α j x = a₀+(d j x+e j x)) →
      (∀ j x, a ≤ α j x) → (∀ j, AxialDerivativesBounded 4 A (α j)) →
      (∀ j, AxialDerivativesBounded 4 ε (e j)) → (∀ j, AxialDerivativesBounded 2 ε (w j)) →
      let Uop (j : ι) := axialProfileMultiplier (U j) (Complex.continuous_re.comp (hUs j).continuous)
      let wop (j : ι) := axialProfileMultiplier (w j) (Complex.continuous_re.comp (hws j).continuous)
      ∀ᶠ j in l, ∀ E : ℝ, ∃ k : Phase,
        ¬ PresentWithPotential (stationaryField (α j) (fun _ => C) 0) ((W₀+(Uop j+wop j))+V) k E := by
  let env := axialDerivativeEnvelope A A
  have henv := axialDerivativeEnvelope_nonneg hA hA
  have henv₂ := summable_axialDerivativeEnvelope_moment hA hA (p := 2) le_rfl
  obtain ⟨N,hN,hRadius⟩ := (eventually_halfShiftReferenceCutoff env ha A a₀).exists
  obtain ⟨τ,hτ,hτQ⟩ := exists_halfShift_height_for_bounded_correction ha₀
    (show 0 ≤ ‖W₀‖+1 by positivity)
  let s := (Real.pi:ℂ)+(τ:ℂ)*Complex.I
  obtain ⟨η,hη,hErr⟩ := exists_small_omittedAxialOperator_of_derivative_bounds N s (δ := 1) zero_lt_one
  let ε := min η 1
  have hε : 0 < ε := lt_min hη zero_lt_one
  refine ⟨ε,hε,?_⟩
  intro α e w hαs hes hws hSplit hFloor hα he hw
  dsimp only
  let ca (j : ι) : Continuous (α j) := Complex.continuous_re.comp (hαs j).continuous
  let cd (j : ι) : Continuous (d j) := Complex.continuous_re.comp (hds j).continuous
  let cU (j : ι) : Continuous (U j) := Complex.continuous_re.comp (hUs j).continuous
  let ce (j : ι) : Continuous (e j) := Complex.continuous_re.comp (hes j).continuous
  let cw (j : ι) : Continuous (w j) := Complex.continuous_re.comp (hws j).continuous
  let DOp (j : ι) := axialProfileMultiplier (d j) (cd j)
  let UOp (j : ι) := axialProfileMultiplier (U j) (cU j)
  let EOp (j : ι) := axialProfileMultiplier (e j) (ce j)
  let WOp (j : ι) := axialProfileMultiplier (w j) (cw j)
  let W (j : ι) := W₀+(UOp j+WOp j)
  let Ω (j : ι) := class39OmittedBlocks s (DOp j) (UOp j)
  let Ωerr (j : ι) := class39OmittedBlocks s (EOp j) (WOp j)
  let q := class39OmittedLagBudget N s (axialDerivativeEnvelope D D) (axialPotentialLagEnvelope U₀ U₀)
  have hLag (j : ι) (r m : ℤ) {v u : CellL2} (hv : AxialL2SupportedOn {r} v)
      (hu : AxialL2SupportedOn {m} u) :
      ‖inner ℂ v (axialProfileMultiplier (α j) (ca j) u)‖ ≤ env (r-m)*‖v‖*‖u‖ :=
    axialProfileMultiplier_inner_le_axialDerivativeEnvelope (α j) (ca j) (hαs j)
      (hα j 0 (by decide)) ((hα j).scalarMomentum_bound (hαs j) (n := 4) le_rfl) r m hv hu
  have hBase (j : ι) := class39OmittedBlocks_lag_data N s (d j) (U j) (cd j) (cU j)
    (hds j) (hUs j) (hd j 0 (by decide)) ((hd j).scalarMomentum_bound (hds j) (n := 4) le_rfl)
    (hU j 0 (by decide)) ((hU j).scalarMomentum_bound (hUs j) (n := 2) le_rfl)
  have hES (j : ι) : Summable (omittedAxialLag N (Ωerr j)) ∧ ‖omittedAxialOperator N (Ωerr j)‖ ≤ 1 :=
    hErr (e j) (w j) (hes j) (hws j)
      (fun x => (he j 0 (by decide) x).trans (min_le_left η 1))
      (fun x => ((he j).scalarMomentum_bound (hes j) (n := 4) le_rfl x).trans (min_le_left η 1))
      (fun x => (hw j 0 (by decide) x).trans (min_le_left η 1))
      (fun x => ((hw j).scalarMomentum_bound (hws j) (n := 2) le_rfl x).trans (min_le_left η 1))
  by_cases hi : Nonempty ι
  · let j₀ := Classical.choice hi
    have hq : ∀ k, 0 ≤ q k := (hBase j₀).1
    have hqsum : Summable q := (hBase j₀).2.1
    have hΩ (j : ι) := (hBase j).2.2
    have hWS (j : ι) : IsSelfAdjoint (W j) := hW₀.add
      ((axialProfileMultiplier_isSelfAdjoint (U j) (cU j)).add
        (axialProfileMultiplier_isSelfAdjoint (w j) (cw j)))
    have hWCap (j : ι) : ‖W j‖ ≤ ‖W₀‖+(U₀+1) := by
      have hBu : ‖UOp j‖ ≤ U₀ := axialProfileMultiplier_opNorm_le_cap _ _ hU₀ (hU j 0 (by decide))
      have hBw : ‖WOp j‖ ≤ 1 := axialProfileMultiplier_opNorm_le_cap _ _ zero_le_one
        (fun x => (hw j 0 (by decide) x).trans (min_le_right η 1))
      exact (norm_add_le _ _).trans (add_le_add le_rfl
        ((norm_add_le _ _).trans (add_le_add hBu hBw)))
    let hOut (j : ι) := continuous_boundedField
      (stationaryField_continuous (α j) (fun _ => C) 0 (ca j) (fun _ _ => continuous_const))
    let hIn := continuous_boundedField
      (stationaryField_continuous (fun _ => a₀) (fun _ => C) 0 continuous_const (fun _ _ => continuous_const))
    let hFree := continuous_boundedField
      (stationaryField_continuous 0 (fun _ => C) 0 continuous_const (fun _ _ => continuous_const))
    let Q (j : ι) := omittedAxialOperator N (Ωerr j)+omittedReferencePotential N W₀
    have hQ (j : ι) : 4*(τ*(2*Real.pi*a₀))⁻¹*‖Q j‖ ≤ 1/4 := by
      apply hτQ
      refine (norm_add_le _ _).trans ?_
      have h₁ := (hES j).2
      have h₂ := norm_omittedReferencePotential_le N W₀
      linarith only [h₁,h₂]
    refine eventually_exists_realOmission_of_preparedFamily l C hCsym hc₀ hC α ca hαs
      ha ha₀ hA hFloor (fun j => hα j 0 (by decide))
      (fun j => (hα j).scalarMomentum_bound (hαs j) (n := 1) (by decide))
      env henv henv₂ hLag N hN hRadius hOut hIn hFree W V hWS hV
      (show 0 ≤ ‖W₀‖+(U₀+1) by positivity) hWCap hτ d U cd cU hD hU₀
      (fun j => hd j 0 (by decide)) (fun j => hU j 0 (by decide)) hdFourier hUFourier
      q hq hqsum Q (fun j => hΩ j) hQ ?_
    intro j E b v u
    have hsum := summable_omittedAxialLag_of_majorant N (Ω j) q hq hqsum (hΩ j)
    have htotal := summable_omittedAxialLag_physical_add N s (DOp j) (EOp j) (UOp j) (WOp j) hsum (hES j).1
    have hm : axialProfileMultiplier (d j+e j) ((cd j).add (ce j)) = DOp j+EOp j :=
      axialProfileMultiplier_add (d j) (e j) (cd j) (ce j) ((cd j).add (ce j))
    have h := halfShiftPhysicalCrossing N (α j) (d j+e j) a₀ (ca j) ((cd j).add (ce j)) (hSplit j)
      (fun _ => C) (fun _ => hCsym) b (hOut j) hIn hFree E τ W₀ (UOp j+WOp j) V hVrow
      (by rw [hm]; exact htotal)
    dsimp only [W] at h ⊢
    conv_lhs => rw [h]
    rw [hm, omittedAxialOperator_physical_add N s (DOp j) (EOp j) (UOp j) (WOp j) hsum (hES j).1]
    simp only [Q,Ωerr,UOp,DOp,EOp,WOp,add_apply,inner_add_right,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right]
    abel
  · have hIsEmpty : IsEmpty ι := not_nonempty_iff.mp hi
    exact Eventually.of_forall (fun j => (hIsEmpty.false j).elim)

end PeriodicAcoustic.Class39
