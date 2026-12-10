import PeriodicAcoustic.Class42VaryingPreparedHighEnergy
import PeriodicAcoustic.Class39SmallErrorOptical

/-! The zero-slope high-energy comparison for actual varying optical
coefficients with common axial and scalar-correction budgets. -/

noncomputable section

open Filter Set UnitAddTorus
open scoped Classical InnerProductSpace

namespace PeriodicAcoustic.Class42

open Class31 Class35 Class37 Class38 Class39 Class43

attribute [local instance] circleHaarMeasureSpace

set_option maxHeartbeats 3000000 in
/-- The comparison height and high-energy cutoff are common to varying
axial optical references and bounded stationary corrections. -/
theorem eventually_exists_highEnergy_realOmission_of_varyingOptical
    {ι : Type*} (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hC : ∀ x : TransversePhase, c₀*(x 0^2+x 1^2) ≤ transverseQuadratic C x)
    {a A D Umax κ₀ κmax : ℝ} (ha : 0 < a) (hA : 0 ≤ A) (hD : 0 ≤ D) (hUmax : 0 ≤ Umax)
    (hκ₀ : 0 < κ₀) (hκmax : κ₀ ≤ κmax) (κ : ι → ℝ) (hκ : ∀ j, κ₀ ≤ κ j ∧ κ j ≤ κmax)
    (α d U : ι → Cell → ℝ)
    (hαs : ∀ j, SmoothPeriodicScalar (fun x => (α j x : ℂ)))
    (hds : ∀ j, SmoothPeriodicScalar (fun x => (d j x : ℂ)))
    (hUs : ∀ j, SmoothPeriodicScalar (fun x => (U j x : ℂ)))
    (hSplit : ∀ j x, α j x = κ j+d j x) (hFloor : ∀ j x, a ≤ α j x)
    (hα : ∀ j, AxialDerivativesBounded 4 A (α j))
    (hd : ∀ j, AxialDerivativesBounded 4 D (d j))
    (hU : ∀ j, AxialDerivativesBounded 2 Umax (U j))
    (hd₀ : ∀ j (n : ℤ), axialProfileCoeff (d j) (Fin.cases n 0) = 0)
    (hU₀ : ∀ j (n : ℤ), axialProfileCoeff (U j) (Fin.cases n 0) = 0)
    (W₀ : ι → CellL2 →L[ℂ] CellL2) (V : CellL2 →L[ℂ] CellL2)
    (hW₀ : ∀ j, IsSelfAdjoint (W₀ j)) (hV : IsSelfAdjoint V)
    {Wmax : ℝ} (hWmax : 0 ≤ Wmax) (hWcap : ∀ j, ‖W₀ j‖ ≤ Wmax)
    (hVrow : ∀ m f, axialL2Projection m (V f) = V (axialL2Projection m f)) :
    ∀ᶠ E : ℝ in atTop, ∀ j,
      let Uop := axialProfileMultiplier (U j) (Complex.continuous_re.comp (hUs j).continuous)
      ∃ k : Phase, ¬ PresentWithPotential (stationaryField (α j) (fun _ => C) 0) ((W₀ j+Uop)+V) k E := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNon
  · exact Eventually.of_forall (fun _ j => (hEmpty.false j).elim)
  let j₀ := Classical.choice hNon
  let env := axialDerivativeEnvelope A A
  have henv := axialDerivativeEnvelope_nonneg hA hA
  have henv₂ := summable_axialDerivativeEnvelope_moment hA hA (p := 2) le_rfl
  obtain ⟨N,hN,hRadius⟩ := (eventually_halfShiftReferenceCutoff env ha A κmax).exists
  obtain ⟨τ,hτ,hτQ⟩ := exists_halfShift_height_for_bounded_correction hκ₀ hWmax
  let s := (Real.pi:ℂ)+(τ:ℂ)*Complex.I
  let ca (j : ι) : Continuous (α j) := Complex.continuous_re.comp (hαs j).continuous
  let cd (j : ι) : Continuous (d j) := Complex.continuous_re.comp (hds j).continuous
  let cU (j : ι) : Continuous (U j) := Complex.continuous_re.comp (hUs j).continuous
  let Uop (j : ι) := axialProfileMultiplier (U j) (cU j)
  let W (j : ι) := W₀ j+Uop j
  let Ω (j : ι) := class39OmittedBlocks s (axialProfileMultiplier (d j) (cd j)) (Uop j)
  let q := class39OmittedLagBudget N s (axialDerivativeEnvelope D D) (axialPotentialLagEnvelope Umax Umax)
  have hLagData (j : ι) := class39OmittedBlocks_lag_data N s (d j) (U j) (cd j) (cU j) (hds j) (hUs j)
    (hd j 0 (by decide)) ((hd j).scalarMomentum_bound (hds j) (n := 4) le_rfl)
    (hU j 0 (by decide)) ((hU j).scalarMomentum_bound (hUs j) (n := 2) le_rfl)
  obtain ⟨hq,hqsum,_⟩ := hLagData j₀
  have hΩ (j : ι) := (hLagData j).2.2
  have hLag (j : ι) (r m : ℤ) {v u : CellL2} (hv : AxialL2SupportedOn {r} v)
      (hu : AxialL2SupportedOn {m} u) :
      ‖inner ℂ v (axialProfileMultiplier (α j) (ca j) u)‖ ≤ env (r-m)*‖v‖*‖u‖ :=
    axialProfileMultiplier_inner_le_axialDerivativeEnvelope (α j) (ca j) (hαs j)
      (hα j 0 (by decide)) ((hα j).scalarMomentum_bound (hαs j) (n := 4) le_rfl) r m hv hu
  let hOut (j : ι) := continuous_boundedField
    (stationaryField_continuous (α j) (fun _ => C) 0 (ca j) (fun _ _ => continuous_const))
  let hIn (j : ι) := continuous_boundedField
    (stationaryField_continuous (fun _ => κ j) (fun _ => C) 0 continuous_const (fun _ _ => continuous_const))
  let hFree := continuous_boundedField
    (stationaryField_continuous 0 (fun _ => C) 0 continuous_const (fun _ _ => continuous_const))
  let Q (j : ι) := omittedReferencePotential N (W₀ j)
  have hQ (j : ι) : 4*(τ*(2*Real.pi*κ₀))⁻¹*‖Q j‖ ≤ 1/4 :=
    hτQ (Q j) ((norm_omittedReferencePotential_le N (W₀ j)).trans
      (mul_le_mul_of_nonneg_left (hWcap j) (by norm_num)))
  have hWS (j : ι) : IsSelfAdjoint (W j) :=
    (hW₀ j).add (axialProfileMultiplier_isSelfAdjoint (U j) (cU j))
  have hW (j : ι) : ‖W j‖ ≤ Wmax+Umax := (norm_add_le _ _).trans
    (add_le_add (hWcap j) (axialProfileMultiplier_opNorm_le_cap _ _ hUmax (hU j 0 (by decide))))
  have hResult := eventually_exists_highEnergy_realOmission_of_varyingPreparedFamily C hCsym hc₀ hC
    α ca hαs ha hκ₀ hA hκmax κ hκ hFloor (fun j => hα j 0 (by decide))
    (fun j => (hα j).scalarMomentum_bound (hαs j) (n := 1) (by decide))
    env henv henv₂ hLag N hN hRadius hOut hIn hFree W V hWS hV
    (add_nonneg hWmax hUmax) hW hτ d U cd cU hd₀ hU₀ hD hUmax
    (fun j => hd j 0 (by decide)) (fun j => hU j 0 (by decide))
    q hq hqsum Q hΩ hQ (by
      intro j E b v u
      have hs := summable_omittedAxialLag_of_majorant N (Ω j) q hq hqsum (hΩ j)
      have hsplit (x : Cell) : α j x = κ j+d j x := hSplit j x
      have h := halfShiftPhysicalCrossing N (α j) (d j) (κ j) (ca j) (cd j) hsplit
        (fun _ => C) (fun _ => hCsym) b (hOut j) (hIn j) hFree E τ (W₀ j) (Uop j) V hVrow hs
      simpa only [W,Ω,Uop,Q,add_apply,inner_add_right,ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.adjoint_inner_right] using congrArg (fun L => inner ℂ v (L u)) h)
  exact hResult.mono fun _ h j => (h j).2

end PeriodicAcoustic.Class42
