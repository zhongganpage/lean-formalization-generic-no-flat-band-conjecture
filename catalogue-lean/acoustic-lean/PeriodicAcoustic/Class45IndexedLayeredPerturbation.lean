import PeriodicAcoustic.Class45IndexedLayeredCriterion
import PeriodicAcoustic.Class41LayeredCrossing
import PeriodicAcoustic.Class39SmallErrorOptical

/-! Uniform axial perturbation tolerance for the indexed layered optical reference. -/

noncomputable section

open Filter Set UnitAddTorus
open scoped Classical InnerProductSpace

namespace PeriodicAcoustic.Class45

open Class31 Class35 Class37 Class38 Class39 Class41 Class43

set_option maxHeartbeats 2400000 in
/-- Given clearance of the finite crossing of the fast part, a single axial
error radius works for varying transverse references and their uniformly
bounded scalar corrections. The clearance uses the unperturbed fast crossing. -/
theorem exists_indexedLayeredOptical_perturbation_radius
    {ι : Type*} (l : Filter ι) (S : ι → Set ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : TransversePhase), z ≠ 0 →
      0 < ∑ i, ∑ j, G y i j*(z i*z j))
    {ap₀ : ℝ} (hap₀ : 0 < ap₀)
    (αref : ι → Cell → ℝ) (hαrefs : ∀ j, SmoothPeriodicScalar (fun x => (αref j x : ℂ)))
    (hTrans : ∀ j, TransverseFunction (αref j))
    {a a₀ A Aref D U₀ : ℝ} (ha : 0 < a) (ha₀ : 0 < a₀)
    (hA : 0 ≤ A) (hAref : 0 ≤ Aref) (hD : 0 ≤ D) (hU₀ : 0 ≤ U₀)
    (hFloorRef : ∀ j x, a₀ ≤ αref j x) (hRefBudget : ∀ j, AxialDerivativesBounded 1 Aref (αref j))
    (d U : ι → Cell → ℝ)
    (hds : ∀ j, SmoothPeriodicScalar (fun x => (d j x : ℂ)))
    (hUs : ∀ j, SmoothPeriodicScalar (fun x => (U j x : ℂ)))
    (hd : ∀ j, AxialDerivativesBounded 4 D (d j))
    (hU : ∀ j, AxialDerivativesBounded 2 U₀ (U j))
    (W₀ : ι → CellL2 →L[ℂ] CellL2) (hW₀ : ∀ j, IsSelfAdjoint (W₀ j))
    {Wmax : ℝ} (hWmax : 0 ≤ Wmax) (hW₀Cap : ∀ j, ‖W₀ j‖ ≤ Wmax)
    (V : CellL2 →L[ℂ] CellL2) (hV : IsSelfAdjoint V)
    (hVrow : ∀ m f, axialL2Projection m (V f) = V (axialL2Projection m f))
    (hClear : ∀ (cutoff : ℕ) {τ : ℝ}, 0 < τ →
      ∀ (rows : Finset ℤ) {L δ : ℝ}, 0 < L → 0 < δ →
      ∀ᶠ j in l, ∀ E ∈ S j, ∃ (b : TransversePhase) (ap : ℝ)
        (hell : RealElliptic (stationaryField (fun _ => ap) G 0) ap₀),
        let χ := finitePaddedShellProjection rows
          (fun r => (paddedTransverseRowShell G hG hGsym ap hap₀ hell b 0 E L r).starProjection)
        let K := class39OmittedBlocks ((Real.pi:ℂ)+(τ:ℂ)*Complex.I)
          (axialProfileMultiplier (d j) (Complex.continuous_re.comp (hds j).continuous))
          (axialProfileMultiplier (U j) (Complex.continuous_re.comp (hUs j).continuous))
        ‖χ.comp ((finiteOmittedAxialMatrix cutoff rows K).comp χ)‖ ≤ δ) :
    ∃ ε > 0, ∀ (α e w : ι → Cell → ℝ)
      (_hαs : ∀ j, SmoothPeriodicScalar (fun x => (α j x : ℂ)))
      (_hes : ∀ j, SmoothPeriodicScalar (fun x => (e j x : ℂ)))
      (hws : ∀ j, SmoothPeriodicScalar (fun x => (w j x : ℂ))),
      (∀ j x, α j x = αref j x+(d j x+e j x)) →
      (∀ j x, a ≤ α j x) → (∀ j, AxialDerivativesBounded 4 A (α j)) →
      (∀ j, AxialDerivativesBounded 4 ε (e j)) → (∀ j, AxialDerivativesBounded 2 ε (w j)) →
      let Uop (j : ι) := axialProfileMultiplier (U j) (Complex.continuous_re.comp (hUs j).continuous)
      let wop (j : ι) := axialProfileMultiplier (w j) (Complex.continuous_re.comp (hws j).continuous)
      ∀ᶠ j in l, ∀ E ∈ S j, ∃ k : Phase,
        ¬ PresentWithPotential (stationaryField (α j) G 0) ((W₀ j+(Uop j+wop j))+V) k E := by
  let env := axialDerivativeEnvelope A A
  have henv := axialDerivativeEnvelope_nonneg hA hA
  have henv₂ := summable_axialDerivativeEnvelope_moment hA hA (p := 2) le_rfl
  obtain ⟨N,hN,hRadius⟩ := (eventually_halfShiftReferenceCutoff env ha (A+Aref) a₀).exists
  obtain ⟨τ,hτ,hτQ⟩ := exists_halfShift_height_for_bounded_correction ha₀
    (show 0 ≤ Wmax+1 by positivity)
  let s := (Real.pi:ℂ)+(τ:ℂ)*Complex.I
  obtain ⟨η,hη,hErr⟩ := exists_small_omittedAxialOperator_of_derivative_bounds N s (δ := 1) zero_lt_one
  let ε := min η 1
  have hε : 0 < ε := lt_min hη zero_lt_one
  refine ⟨ε,hε,?_⟩
  intro α e w hαs hes hws hSplit hFloor hα he hw
  dsimp only
  let ca (j : ι) : Continuous (α j) := Complex.continuous_re.comp (hαs j).continuous
  let cref (j : ι) : Continuous (αref j) := Complex.continuous_re.comp (hαrefs j).continuous
  let cd (j : ι) : Continuous (d j) := Complex.continuous_re.comp (hds j).continuous
  let cU (j : ι) : Continuous (U j) := Complex.continuous_re.comp (hUs j).continuous
  let ce (j : ι) : Continuous (e j) := Complex.continuous_re.comp (hes j).continuous
  let cw (j : ι) : Continuous (w j) := Complex.continuous_re.comp (hws j).continuous
  let DOp (j : ι) := axialProfileMultiplier (d j) (cd j)
  let UOp (j : ι) := axialProfileMultiplier (U j) (cU j)
  let EOp (j : ι) := axialProfileMultiplier (e j) (ce j)
  let WOp (j : ι) := axialProfileMultiplier (w j) (cw j)
  let W (j : ι) := W₀ j+(UOp j+WOp j)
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
  have hErrBudget (j : ι) : Summable (omittedAxialLag N (Ωerr j)) ∧
      ‖omittedAxialOperator N (Ωerr j)‖ ≤ 1 :=
    hErr (e j) (w j) (hes j) (hws j)
      (fun x => (he j 0 (by decide) x).trans (min_le_left η 1))
      (fun x => ((he j).scalarMomentum_bound (hes j) (n := 4) le_rfl x).trans (min_le_left η 1))
      (fun x => (hw j 0 (by decide) x).trans (min_le_left η 1))
      (fun x => ((hw j).scalarMomentum_bound (hws j) (n := 2) le_rfl x).trans (min_le_left η 1))
  have hq : ∀ k, 0 ≤ q k := class39OmittedLagBudget_nonneg N s _ _
    (axialDerivativeEnvelope_nonneg hD hD) (axialPotentialLagEnvelope_nonneg hU₀ hU₀)
  have hDsum (p : ℕ) (hp : p ≤ 2) :=
    summable_axialDerivativeEnvelope_moment hD hD hp
  have hqsum : Summable q :=
    class39OmittedLagBudget_summable N s _ _
      (by simpa only [pow_zero,one_mul] using hDsum 0 (by decide))
      (by simpa only [pow_one] using hDsum 1 (by decide))
      (hDsum 2 le_rfl) (summable_axialPotentialLagEnvelope U₀ U₀)
  have hΩ (j : ι) := (hBase j).2.2
  have hWS (j : ι) : IsSelfAdjoint (W j) := (hW₀ j).add
    ((axialProfileMultiplier_isSelfAdjoint (U j) (cU j)).add
      (axialProfileMultiplier_isSelfAdjoint (w j) (cw j)))
  have hWCap (j : ι) : ‖W j‖ ≤ Wmax+(U₀+1) := by
    have hBu : ‖UOp j‖ ≤ U₀ := axialProfileMultiplier_opNorm_le_cap _ _ hU₀ (hU j 0 (by decide))
    have hBw : ‖WOp j‖ ≤ 1 := axialProfileMultiplier_opNorm_le_cap _ _ zero_le_one
      (fun x => (hw j 0 (by decide) x).trans (min_le_right η 1))
    exact (norm_add_le _ _).trans (add_le_add (hW₀Cap j)
      ((norm_add_le _ _).trans (add_le_add hBu hBw)))
  let hOut (j : ι) := continuous_boundedField (stationaryField_continuous (α j) G 0 (ca j) hG)
  let hIn (j : ι) := continuous_boundedField (stationaryField_continuous (αref j) G 0 (cref j) hG)
  let hFree := continuous_boundedField (stationaryField_continuous 0 G 0 continuous_const hG)
  let Q (j : ι) := omittedAxialOperator N (Ωerr j)+omittedReferencePotential N (W₀ j)
  have hQ (j : ι) : 4*(τ*(2*Real.pi*a₀))⁻¹*‖Q j‖ ≤ 1/4 := by
    apply hτQ
    refine (norm_add_le _ _).trans ?_
    have h₁ := (hErrBudget j).2
    have h₂ := norm_omittedReferencePotential_le N (W₀ j)
    linarith only [h₁,h₂,hW₀Cap j]
  refine eventually_exists_realOmission_of_indexedLayeredReference l S G hG hGsym hGpos hap₀ α ca hαs
    αref cref hαrefs ha ha₀ (add_nonneg hA hAref) (add_nonneg hA hAref) hFloor hFloorRef
    (fun j x => (hα j 0 (by decide) x).trans (le_add_of_nonneg_right hAref))
    (fun j x => (hRefBudget j 0 (by decide) x).trans (le_add_of_nonneg_left hA))
    (fun j x => ((hα j).scalarMomentum_bound (hαs j) (n := 1) (by decide) x).trans
      (le_add_of_nonneg_right hAref))
    (fun j x => ((hRefBudget j).scalarMomentum_bound (hαrefs j) (n := 1) le_rfl x).trans
      (le_add_of_nonneg_left hA))
    env henv henv₂ hLag N hN hRadius hOut hIn hFree W (fun _ => V) hWS (fun _ => hV)
    (show 0 ≤ Wmax+(U₀+1) by positivity) (norm_nonneg V) hWCap (fun _ => le_rfl)
    hτ Ω q hq hqsum Q hΩ hQ ?_
    (hClear N hτ)
  intro j E b v u
  have hsum := summable_omittedAxialLag_of_majorant N (Ω j) q hq hqsum (hΩ j)
  have htotal := summable_omittedAxialLag_physical_add N s (DOp j) (EOp j) (UOp j) (WOp j)
    hsum (hErrBudget j).1
  have hm : axialProfileMultiplier (d j+e j) ((cd j).add (ce j)) = DOp j+EOp j :=
    axialProfileMultiplier_add (d j) (e j) (cd j) (ce j) ((cd j).add (ce j))
  have halpha : α j = fun x => αref j x+(d j+e j) x := funext (hSplit j)
  have hOut' : BoundedField (stationaryField (fun x => αref j x+(d j+e j) x) G 0) :=
    continuous_boundedField (stationaryField_continuous _ G 0 ((cref j).add ((cd j).add (ce j))) hG)
  have hCross := layeredHalfShiftPhysicalCrossing N (αref j) (d j+e j) (cref j) ((cd j).add (ce j)) (hTrans j)
    G hGsym b hOut' (hIn j) hFree E τ (W₀ j) (UOp j+WOp j) V hVrow
    (by rw [hm]; exact htotal)
  have hαeq : complexPencilWithPotential (stationaryField (fun x => αref j x+(d j+e j) x) G 0)
      hOut' E ((W₀ j+(UOp j+WOp j))+V) (halfShiftPhase b τ) =
      complexPencilWithPotential (stationaryField (α j) G 0) (hOut j)
        E (W j+V) (halfShiftPhase b τ) := by
    simp only [W,halpha]
  dsimp only at hCross ⊢
  rw [hαeq, hm, omittedAxialOperator_physical_add N s (DOp j) (EOp j) (UOp j) (WOp j)
    hsum (hErrBudget j).1] at hCross
  conv_lhs => rw [hCross]
  simp only [Q,Ω,Ωerr,add_apply,inner_add_right,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]
  abel

end PeriodicAcoustic.Class45

