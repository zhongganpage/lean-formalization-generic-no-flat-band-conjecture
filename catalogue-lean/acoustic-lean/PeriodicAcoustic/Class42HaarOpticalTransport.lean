import PeriodicAcoustic.Class42HaarReferenceBounds
import PeriodicAcoustic.Class42VaryingOpticalHighEnergy
import PeriodicAcoustic.Class40OpticalZeroMean
import PeriodicAcoustic.Class39ConstantTransverseSmallError

/-! Original-fibre high-energy omission once the family of normalized
Haar optical charts has common quantitative bounds. -/

noncomputable section

open Filter Set UnitAddTorus
open scoped ContDiff Topology

namespace PeriodicAcoustic.Class42

open Class35 Class37 Class38 Class39 Class40 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem positive_transverseHaarReference {α : Cell → ℝ}
    (hα : SmoothPeriodicScalar (fun x => (α x : ℂ))) {a : ℝ} (ha : 0 < a)
    (hFloor : ∀ x, a ≤ α x) (t : ℝ) : 0 < transverseHaarReference α t :=
  ha.trans_le (transverseHaarReference_lower α (Complex.continuous_re.comp hα.continuous) hFloor t)

set_option maxHeartbeats 4500000 in
/-- The remaining quantitative chart requirement is the common floor
and derivative budgets of the actual optical coefficient and its two
scalar corrections. The zero modes and original-fibre correspondence
are consequences of the normalized Haar reference. -/
theorem eventually_uniform_highEnergy_omission_of_haarOpticalBudgets
    {ι : Type*} (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hC : ∀ x : TransversePhase, c₀*(x 0^2+x 1^2) ≤ transverseQuadratic C x)
    (α : ι → Cell → ℝ) (hα : ∀ i, SmoothPeriodicScalar (fun x => (α i x : ℂ)))
    {a B : ℝ} (ha : 0 < a) (haB : a ≤ B)
    (hFloor : ∀ i x, a ≤ α i x) (hBudget : ∀ i, AxialDerivativesBounded 4 B (α i))
    (V : Cell → ℝ) (hV : BoundedPotential V) (hVt : TransverseFunction V)
    (hChart :
      let a₀ (i : ι) := transverseHaarReference (α i)
      let T (i : ι) := fixedAxialOpticalDisplacement (a₀ i) (transverseHaarReference_smooth (α i) (hα i))
        (transverseHaarReference_periodic (α i)) (positive_transverseHaarReference (hα i) ha (hFloor i))
      let J (i : ι) := axialProfile (opticalJacobian (a₀ i) (fun _ => 1))
      let f (i : ι) := axialOpticalHalfDensity (T i).ψ (J i)
      let κ (i : ι) := 1/(opticalLength (a₀ i) (fun _ => 1))^2
      let A (i : ι) := axialOpticalTransportedProfile (T i).ψ (J i) (α i)
      let d (i : ι) := axialOpticalTransportedProfile (T i).ψ (J i) (α i-axialProfile (a₀ i))
      let U (i : ι) := axialDensityCorrection (d i) (f i)
      let W (i : ι) := axialDensityCorrection (fun _ => κ i) (f i)
      ∃ a' > 0, ∃ Amax ≥ 0, ∃ Dmax ≥ 0, ∃ Umax ≥ 0, ∃ Wmax ≥ 0,
        (∀ i x, a' ≤ A i x) ∧
        (∀ i, AxialDerivativesBounded 4 Amax (A i)) ∧
        (∀ i, AxialDerivativesBounded 4 Dmax (d i)) ∧
        (∀ i, AxialDerivativesBounded 2 Umax (U i)) ∧
        (∀ i x, |W i x| ≤ Wmax)) :
    ∀ᶠ E : ℝ in atTop, ∀ i,
      ∃ k : Phase, ¬ PresentWithPotential (stationaryField (α i) (fun _ => C) 0)
        (potentialOperator V hV) k E := by
  let a₀ (i : ι) := transverseHaarReference (α i)
  let ha₀ (i : ι) := transverseHaarReference_smooth (α i) (hα i)
  let hper (i : ι) := transverseHaarReference_periodic (α i)
  let hpos (i : ι) := positive_transverseHaarReference (hα i) ha (hFloor i)
  let T (i : ι) := fixedAxialOpticalDisplacement (a₀ i) (ha₀ i) (hper i) (hpos i)
  let j (i : ι) := opticalJacobian (a₀ i) (fun _ => 1)
  let J (i : ι) := axialProfile (j i)
  let f (i : ι) := axialOpticalHalfDensity (T i).ψ (J i)
  let κ (i : ι) := 1/(opticalLength (a₀ i) (fun _ => 1))^2
  let A (i : ι) := axialOpticalTransportedProfile (T i).ψ (J i) (α i)
  let β (i : ι) := α i-axialProfile (a₀ i)
  let d (i : ι) := axialOpticalTransportedProfile (T i).ψ (J i) (β i)
  let U (i : ι) := axialDensityCorrection (d i) (f i)
  let W (i : ι) := axialDensityCorrection (fun _ => κ i) (f i)
  have hjper (i : ι) := opticalJacobian_periodic (a₀ i) (fun _ => 1) (hper i) (fun _ => rfl)
  have hjs (i : ι) := opticalJacobian_smooth (a₀ i) (fun _ => 1) (ha₀ i) contDiff_const
    (hpos i) (fun _ => zero_lt_one)
  have hjpos (i : ι) := opticalJacobian_pos (a₀ i) (fun _ => 1) (ha₀ i).continuous
    continuous_const (hpos i) (fun _ => zero_lt_one)
  have hJs (i : ι) := axialProfile_smooth (j i) (hjper i) (hjs i)
  have hJpos (i : ι) := axialProfile_positive (j i) (hjpos i)
  have hfs (i : ι) := axialOpticalHalfDensity_smooth (T i).ψ (T i).smooth_inverse (J i) (hJs i) (hJpos i)
  have hfpos (i : ι) := axialOpticalHalfDensity_pos (T i).ψ (J i) (hJpos i)
  have hβ (i : ι) : SmoothPeriodicScalar (fun x => (β i x : ℂ)) := by
    have href : SmoothPeriodicScalar (fun x => (axialProfile (a₀ i) x : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (axialProfile_smooth (a₀ i) (hper i) (ha₀ i))
    simp only [β,Pi.sub_apply,Complex.ofReal_sub]
    exact (hα i).sub href
  have hAs (i : ι) : SmoothPeriodicScalar (fun x => (A i x : ℂ)) :=
    axialOpticalTransportedProfile_smooth (T i).ψ (T i).smooth_inverse (J i) (α i) (hJs i) (hα i)
  have hds (i : ι) : SmoothPeriodicScalar (fun x => (d i x : ℂ)) :=
    axialOpticalTransportedProfile_smooth (T i).ψ (T i).smooth_inverse (J i) (β i) (hJs i) (hβ i)
  have hUs (i : ι) : SmoothPeriodicScalar (fun x => (U i x : ℂ)) :=
    axialDensityCorrection_smooth (d i) (f i) (hds i) (hfs i) (hfpos i)
  have hWs (i : ι) : SmoothPeriodicScalar (fun x => (W i x : ℂ)) :=
    axialDensityCorrection_smooth _ (f i) contDiff_const (hfs i) (hfpos i)
  have hSplit (i : ι) (x : Cell) :
      A i x = κ i+d i x ∧ axialDensityCorrection (A i) (f i) x = W i x+U i x :=
    (fixedAxialOptical_correction_split (a₀ i) (ha₀ i) (hper i) (hpos i) (α i) (hα i)).2 x
  have hMeans (i : ι) (n : ℤ) :
      axialProfileCoeff (d i) (Fin.cases n 0) = 0 ∧ axialProfileCoeff (U i) (Fin.cases n 0) = 0 :=
    fixedAxialOptical_haarReference_zero_transverse (α i) (hα i) (hpos i) n
  let cW (i : ι) : Continuous (W i) := Complex.continuous_re.comp (hWs i).continuous
  let cU (i : ι) : Continuous (U i) := Complex.continuous_re.comp (hUs i).continuous
  let Wop (i : ι) := axialProfileMultiplier (W i) (cW i)
  let Vop := potentialOperator V hV
  obtain ⟨a',ha',Am,hAm,Dm,hDm,Um,hUm,Wm,hWm,hAf,hAb,hDb,hUb,hWb⟩ := hChart
  have hOmit := eventually_exists_highEnergy_realOmission_of_varyingOptical C hCsym hc₀ hC
    ha' hAm hDm hUm ha haB κ (fun i => transverseHaarReference_opticalStrength_bounds
      (hα i) ha (hFloor i) (hBudget i))
    A d U hAs hds hUs (fun i x => (hSplit i x).1) hAf hAb hDb hUb
    (fun i n => (hMeans i n).1) (fun i n => (hMeans i n).2)
    Wop Vop (fun i => axialProfileMultiplier_isSelfAdjoint (W i) (cW i))
    (potentialOperator_isSelfAdjoint V hV) hWm
    (fun i => axialProfileMultiplier_opNorm_le_cap _ _ hWm (hWb i))
    (transversePotential_commutes_axial V hV hVt)
  filter_upwards [hOmit] with E hE
  intro i
  obtain ⟨k,hk⟩ := hE i
  obtain ⟨hCorr,hEq⟩ := fixedAxialOptical_presentWithPotential_iff
    (a₀ i) (ha₀ i) (hper i) (hpos i) (α i) (hα i) (fun _ => C)
    (fun _ _ => continuous_const) (fun _ => hCsym) V hV hVt
  refine ⟨k,fun h => hk ?_⟩
  have hExact : ∃ hPot : BoundedPotential (axialDensityCorrection (A i) (f i)),
      PresentWithPotential (stationaryField (A i) (fun _ => C) 0)
        (potentialOperator (axialDensityCorrection (A i) (f i)) hPot+Vop) k E :=
    ⟨hCorr,(hEq k E).mp h⟩
  have hSplitW : axialDensityCorrection (A i) (f i) = W i+U i := funext (fun x => (hSplit i x).2)
  rw [hSplitW] at hExact
  obtain ⟨hPot,hState⟩ := hExact
  have hOp : potentialOperator (W i+U i) hPot =
      Wop i+axialProfileMultiplier (U i) (cU i) :=
    (potentialOperator_eq_axialProfileMultiplier _ hPot ((cW i).add (cU i))).trans
      (axialProfileMultiplier_add (W i) (U i) (cW i) (cU i) ((cW i).add (cU i)))
  rwa [hOp] at hState

end PeriodicAcoustic.Class42
