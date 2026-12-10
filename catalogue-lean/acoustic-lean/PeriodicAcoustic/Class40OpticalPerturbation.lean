import PeriodicAcoustic.Class40PhysicalHighEnergy
import PeriodicAcoustic.Class39SmallErrorOptical

/-! The zero transverse mean selects one high-energy cutoff valid for
every sufficiently small admissible perturbation of the optical profile. -/

noncomputable section

open Filter Set UnitAddTorus
open scoped Classical InnerProductSpace

namespace PeriodicAcoustic.Class40

open Class31 Class35 Class37 Class38 Class39 Class43

attribute [local instance] circleHaarMeasureSpace

/-- The actual axial coefficient and its two error terms in the fixed
optical coordinates. The unperturbed principal difference is `d`. -/
structure OpticalHighEnergyPerturbation (d : Cell → ℝ) (a a₀ A ε : ℝ) where
  profile : Cell → ℝ
  principalError : Cell → ℝ
  potentialError : Cell → ℝ
  profileSmooth : SmoothPeriodicScalar (fun x => (profile x : ℂ))
  principalErrorSmooth : SmoothPeriodicScalar (fun x => (principalError x : ℂ))
  potentialErrorSmooth : SmoothPeriodicScalar (fun x => (potentialError x : ℂ))
  split : ∀ x, profile x = a₀+(d x+principalError x)
  floor : ∀ x, a ≤ profile x
  budget : AxialDerivativesBounded 4 A profile
  principalBudget : AxialDerivativesBounded 4 ε principalError
  potentialBudget : AxialDerivativesBounded 2 ε potentialError

set_option maxHeartbeats 2100000 in
theorem exists_highEnergy_optical_perturbation_radius
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hC : ∀ x : TransversePhase, c₀*(x 0^2+x 1^2) ≤ transverseQuadratic C x)
    {a a₀ A D U₀ : ℝ} (ha : 0 < a) (ha₀ : 0 < a₀) (hA : 0 ≤ A) (hU₀ : 0 ≤ U₀)
    (d U : Cell → ℝ)
    (hds : SmoothPeriodicScalar (fun x => (d x : ℂ)))
    (hUs : SmoothPeriodicScalar (fun x => (U x : ℂ)))
    (hd : AxialDerivativesBounded 4 D d) (hU : AxialDerivativesBounded 2 U₀ U)
    (hd₀ : ∀ n : ℤ, axialProfileCoeff d (Fin.cases n 0) = 0)
    (hU₀mean : ∀ n : ℤ, axialProfileCoeff U (Fin.cases n 0) = 0)
    (W₀ V : CellL2 →L[ℂ] CellL2) (hW₀ : IsSelfAdjoint W₀) (hV : IsSelfAdjoint V)
    (hVrow : ∀ m f, axialL2Projection m (V f) = V (axialL2Projection m f)) :
    ∃ ε > 0, ∀ᶠ E : ℝ in atTop, ∀ p : OpticalHighEnergyPerturbation d a a₀ A ε,
      let Uop := axialProfileMultiplier U (Complex.continuous_re.comp hUs.continuous)
      let wop := axialProfileMultiplier p.potentialError
        (Complex.continuous_re.comp p.potentialErrorSmooth.continuous)
      ∃ k : Phase, ¬ PresentWithPotential (stationaryField p.profile (fun _ => C) 0)
        ((W₀+(Uop+wop))+V) k E := by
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
  let I := OpticalHighEnergyPerturbation d a a₀ A ε
  let cd : Continuous d := Complex.continuous_re.comp hds.continuous
  let cU : Continuous U := Complex.continuous_re.comp hUs.continuous
  let ca (p : I) : Continuous p.profile := Complex.continuous_re.comp p.profileSmooth.continuous
  let ce (p : I) : Continuous p.principalError := Complex.continuous_re.comp p.principalErrorSmooth.continuous
  let cw (p : I) : Continuous p.potentialError := Complex.continuous_re.comp p.potentialErrorSmooth.continuous
  let DOp := axialProfileMultiplier d cd
  let UOp := axialProfileMultiplier U cU
  let EOp (p : I) := axialProfileMultiplier p.principalError (ce p)
  let WOp (p : I) := axialProfileMultiplier p.potentialError (cw p)
  let W (p : I) := W₀+(UOp+WOp p)
  let Ω := class39OmittedBlocks s DOp UOp
  let Ωerr (p : I) := class39OmittedBlocks s (EOp p) (WOp p)
  let q := class39OmittedLagBudget N s (axialDerivativeEnvelope D D) (axialPotentialLagEnvelope U₀ U₀)
  obtain ⟨hq,hqsum,hΩ⟩ := class39OmittedBlocks_lag_data N s d U cd cU hds hUs
    (hd 0 (by decide)) (hd.scalarMomentum_bound hds (n := 4) le_rfl)
    (hU 0 (by decide)) (hU.scalarMomentum_bound hUs (n := 2) le_rfl)
  have hLag (p : I) (r m : ℤ) {v u : CellL2} (hv : AxialL2SupportedOn {r} v)
      (hu : AxialL2SupportedOn {m} u) :
      ‖inner ℂ v (axialProfileMultiplier p.profile (ca p) u)‖ ≤ env (r-m)*‖v‖*‖u‖ :=
    axialProfileMultiplier_inner_le_axialDerivativeEnvelope p.profile (ca p) p.profileSmooth
      (p.budget 0 (by decide)) (p.budget.scalarMomentum_bound p.profileSmooth (n := 4) le_rfl) r m hv hu
  have hES (p : I) : Summable (omittedAxialLag N (Ωerr p)) ∧ ‖omittedAxialOperator N (Ωerr p)‖ ≤ 1 :=
    hErr p.principalError p.potentialError p.principalErrorSmooth p.potentialErrorSmooth
      (fun x => (p.principalBudget 0 (by decide) x).trans (min_le_left η 1))
      (fun x => (p.principalBudget.scalarMomentum_bound p.principalErrorSmooth (n := 4) le_rfl x).trans
        (min_le_left η 1))
      (fun x => (p.potentialBudget 0 (by decide) x).trans (min_le_left η 1))
      (fun x => (p.potentialBudget.scalarMomentum_bound p.potentialErrorSmooth (n := 2) le_rfl x).trans
        (min_le_left η 1))
  have hWS (p : I) : IsSelfAdjoint (W p) := hW₀.add
    ((axialProfileMultiplier_isSelfAdjoint U cU).add
      (axialProfileMultiplier_isSelfAdjoint p.potentialError (cw p)))
  have hWCap (p : I) : ‖W p‖ ≤ ‖W₀‖+(U₀+1) := by
    have hBu : ‖UOp‖ ≤ U₀ := axialProfileMultiplier_opNorm_le_cap _ _ hU₀ (hU 0 (by decide))
    have hBw : ‖WOp p‖ ≤ 1 := axialProfileMultiplier_opNorm_le_cap _ _ zero_le_one
      (fun x => (p.potentialBudget 0 (by decide) x).trans (min_le_right η 1))
    exact (norm_add_le _ _).trans (add_le_add le_rfl
      ((norm_add_le _ _).trans (add_le_add hBu hBw)))
  let hOut (p : I) := continuous_boundedField
    (stationaryField_continuous p.profile (fun _ => C) 0 (ca p) (fun _ _ => continuous_const))
  let hIn := continuous_boundedField
    (stationaryField_continuous (fun _ => a₀) (fun _ => C) 0 continuous_const (fun _ _ => continuous_const))
  let hFree := continuous_boundedField
    (stationaryField_continuous 0 (fun _ => C) 0 continuous_const (fun _ _ => continuous_const))
  let Q (p : I) := omittedAxialOperator N (Ωerr p)+omittedReferencePotential N W₀
  have hQ (p : I) : 4*(τ*(2*Real.pi*a₀))⁻¹*‖Q p‖ ≤ 1/4 := by
    apply hτQ
    refine (norm_add_le _ _).trans ?_
    have h₁ := (hES p).2
    have h₂ := norm_omittedReferencePotential_le N W₀
    linarith only [h₁,h₂]
  have hResult := eventually_exists_highEnergy_realOmission_of_preparedFamily C hCsym hc₀ hC
    (fun p : I => p.profile) ca (fun p => p.profileSmooth)
    ha ha₀ hA (fun p => p.floor) (fun p => p.budget 0 (by decide))
    (fun p => p.budget.scalarMomentum_bound p.profileSmooth (n := 1) (by decide))
    env henv henv₂ hLag N hN hRadius hOut hIn hFree W V hWS hV
    (show 0 ≤ ‖W₀‖+(U₀+1) by positivity) hWCap hτ d U cd cU hd₀ hU₀mean
    q hq hqsum Q hΩ hQ (by
      intro p E b v u
      have hs := summable_omittedAxialLag_of_majorant N Ω q hq hqsum hΩ
      have htotal := summable_omittedAxialLag_physical_add N s DOp (EOp p) UOp (WOp p) hs (hES p).1
      have hm : axialProfileMultiplier (d+p.principalError) (cd.add (ce p)) = DOp+EOp p :=
        axialProfileMultiplier_add d p.principalError cd (ce p) (cd.add (ce p))
      have h := halfShiftPhysicalCrossing N p.profile (d+p.principalError) a₀ (ca p) (cd.add (ce p)) p.split
        (fun _ => C) (fun _ => hCsym) b (hOut p) hIn hFree E τ W₀ (UOp+WOp p) V hVrow
        (by rw [hm]; exact htotal)
      dsimp only [W] at h ⊢
      conv_lhs => rw [h]
      rw [hm,omittedAxialOperator_physical_add N s DOp (EOp p) UOp (WOp p) hs (hES p).1]
      simp only [Q,Ωerr,UOp,DOp,EOp,WOp,add_apply,inner_add_right,ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.adjoint_inner_right]
      abel)
  exact hResult.mono fun _ h p => (h p).2

end PeriodicAcoustic.Class40
