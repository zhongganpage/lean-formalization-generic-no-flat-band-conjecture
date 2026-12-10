import PeriodicAcoustic.Class39OpticalFixedPotential
import PeriodicAcoustic.Class39OpticalC1NoFlat

/-! Class 39 with the fixed transverse reference C and an arbitrary fixed
bounded real potential depending only on the transverse coordinate. -/

noncomputable section

open Filter Set UnitAddTorus
open scoped ContDiff Topology

namespace PeriodicAcoustic.Class39

open Class35 Class37 Class43
attribute [local instance] circleHaarMeasureSpace

private theorem potentialOperator_congr {V W : Cell → ℝ} (hV : BoundedPotential V)
    (hW : BoundedPotential W) (he : V = W) : potentialOperator V hV = potentialOperator W hW := by
  subst W
  rfl

set_option maxHeartbeats 1300000 in
/-- A common positive axial floor and bounds through the fourth axial
derivative suffice. For each fixed transverse mode only the zeroth and
first axial derivatives are required to converge uniformly in the axial
variable. The sequence index is simultaneous over every energy. -/
theorem eventually_exists_realOmission_with_transversePotential_of_fixedAxialOptical
    {ι : Type*} (l : Filter ι)
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hC : ∀ x : TransversePhase, c₀*(x 0^2+x 1^2) ≤ transverseQuadratic C x)
    (a₀ : ℝ → ℝ) (ha₀ : ContDiff ℝ ∞ a₀) (hper : Function.Periodic a₀ 1) (hpos : ∀ t, 0 < a₀ t)
    (α : ι → Cell → ℝ) (hα : ∀ i, SmoothPeriodicScalar (fun x => (α i x : ℂ)))
    {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hFloor : ∀ i x, a ≤ α i x) (hBudget : ∀ i, AxialDerivativesBounded 4 B (α i))
    (V : Cell → ℝ) (hV : BoundedPotential V) (htrans : TransverseFunction V)
    (h₀ : ∀ q : TransverseIndex,
      TendstoUniformly (fun i s => opticalTransverseSliceCoeff (α i-axialProfile a₀) s q) 0 l)
    (h₁ : ∀ q : TransverseIndex, TendstoUniformly
      (fun i s => opticalTransverseSliceCoeff (realCoordinateDeriv 0 (α i-axialProfile a₀)) s q) 0 l) :
    ∀ᶠ i in l, ∀ E : ℝ, ∃ k : Phase,
      ¬ PresentWithPotential (stationaryField (α i) (fun _ => C) 0) (potentialOperator V hV) k E := by
  let D := fixedAxialOpticalDisplacement a₀ ha₀ hper hpos
  let J := axialProfile (opticalJacobian a₀ (fun _ => 1))
  let κ := (1/opticalLength a₀ (fun _ => 1)^2 : ℝ)
  let f := axialOpticalHalfDensity D.ψ J
  let A (i : ι) := axialOpticalTransportedProfile D.ψ J (α i)
  let d (i : ι) := axialOpticalTransportedProfile D.ψ J (α i-axialProfile a₀)
  let W₀ := axialDensityCorrection (fun _ => κ) f
  let U (i : ι) := axialDensityCorrection (d i) f
  obtain ⟨a',ha',B',hB',hκ,_,hW₀s,hFamily,hFourier,_⟩ :=
    prepare_fixedAxialOptical_family l a₀ ha₀ hper hpos α hα ha hB hFloor hBudget h₀ h₁
      (fun _ => C) (fun _ _ => continuous_const) (fun _ => hCsym)
  have hAs (i : ι) : SmoothPeriodicScalar (fun x => (A i x : ℂ)) := (hFamily i).1
  have hds (i : ι) : SmoothPeriodicScalar (fun x => (d i x : ℂ)) := (hFamily i).2.1
  have hUs (i : ι) : SmoothPeriodicScalar (fun x => (U i x : ℂ)) := (hFamily i).2.2.1
  have hAx (i : ι) : AxialDerivativesBounded 4 B' (A i) := (hFamily i).2.2.2.2.1
  have hdx (i : ι) : AxialDerivativesBounded 4 B' (d i) := (hFamily i).2.2.2.2.2.1
  have hUx (i : ι) : AxialDerivativesBounded 3 B' (U i) := (hFamily i).2.2.2.2.2.2
  have hFin (n : Index) : Fin.cases (n 0) (fun i : Fin 2 => n i.succ) = n := by
    funext i
    exact Fin.cases rfl (fun j => rfl) i
  have hAll (n : Index) := hFourier (n 0) (fun i : Fin 2 => n i.succ)
  simp only [hFin] at hAll
  let hW₀ : Continuous W₀ := Complex.continuous_re.comp hW₀s.continuous
  let hU (i : ι) : Continuous (U i) := Complex.continuous_re.comp (hUs i).continuous
  let W := axialProfileMultiplier W₀ hW₀
  let Z := potentialOperator V hV
  have hZ : IsSelfAdjoint Z := potentialOperator_isSelfAdjoint V hV
  have hZrow (m : ℤ) (v : CellL2) : axialL2Projection m (Z v) = Z (axialL2Projection m v) :=
    transversePotential_commutes_axial V hV htrans m v
  have homit := eventually_exists_realOmission_of_opticalCoefficients l C hCsym hc₀ hC
    A d U hAs hds hUs ha' hκ hB' hB' hB' hB' hB'
    (fun i x => ((hFamily i).2.2.2.1 x).2) (fun i x => ((hFamily i).2.2.2.1 x).1)
    (fun i => hAx i 0 (by decide))
    (fun i => (hAx i).scalarMomentum_bound (hAs i) (n := 1) (by decide))
    (fun i => (hAx i).scalarMomentum_bound (hAs i) (n := 4) (by decide))
    (fun i => hdx i 0 (by decide))
    (fun i => (hdx i).scalarMomentum_bound (hds i) (n := 4) (by decide))
    (fun i => hUx i 0 (by decide))
    (fun i => (hUx i).scalarMomentum_bound (hUs i) (n := 2) (by decide))
    (fun n => (hAll n).1) (fun n => (hAll n).2)
    W Z (axialProfileMultiplier_isSelfAdjoint W₀ hW₀) hZ hZrow
  filter_upwards [homit] with i hi
  intro E
  obtain ⟨k,hk⟩ := hi E
  obtain ⟨hCorr,hEquiv⟩ := fixedAxialOptical_presentWithPotential_iff a₀ ha₀ hper hpos
    (α i) (hα i) (fun _ => C) (fun _ _ => continuous_const) (fun _ => hCsym) V hV htrans
  have hCorrEq : axialDensityCorrection (A i) f = W₀+U i := by
    funext x
    exact ((fixedAxialOptical_correction_split a₀ ha₀ hper hpos (α i) (hα i)).2 x).2
  let hSum : BoundedPotential (W₀+U i) := continuous_boundedPotential (hW₀.add (hU i))
  have hPot : potentialOperator (axialDensityCorrection (A i) f) hCorr =
      W+axialProfileMultiplier (U i) (hU i) :=
    (potentialOperator_congr hCorr hSum hCorrEq).trans <|
      (potentialOperator_eq_axialProfileMultiplier (W₀+U i) hSum (hW₀.add (hU i))).trans
        (axialProfileMultiplier_add W₀ (U i) hW₀ (hU i) (hW₀.add (hU i)))
  refine ⟨k,fun h => hk ?_⟩
  have hp : PresentWithPotential (stationaryField (A i) (fun _ => C) 0)
      (potentialOperator (axialDensityCorrection (A i) f) hCorr+Z) k E := (hEquiv k E).mp h
  rwa [hPot] at hp

/-- Uniform convergence of each transverse Fourier mode of the profile
difference and of its usual axial derivative implies eventual simultaneous
exclusion of every flat energy. -/
theorem eventually_exists_realOmission_with_transversePotential_of_fixedAxialOptical_C1
    {ι : Type*} (l : Filter ι)
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hC : ∀ x : TransversePhase, c₀*(x 0^2+x 1^2) ≤ transverseQuadratic C x)
    (a₀ : ℝ → ℝ) (ha₀ : ContDiff ℝ ∞ a₀) (hper : Function.Periodic a₀ 1) (hpos : ∀ t, 0 < a₀ t)
    (α : ι → Cell → ℝ) (hα : ∀ i, SmoothPeriodicScalar (fun x => (α i x : ℂ)))
    {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hFloor : ∀ i x, a ≤ α i x) (hBudget : ∀ i, AxialDerivativesBounded 4 B (α i))
    (V : Cell → ℝ) (hV : BoundedPotential V) (htrans : TransverseFunction V)
    (hC1 : ∀ q : TransverseIndex,
      TendstoUniformly (fun i (t : ℝ) => opticalTransverseSliceCoeff (α i-axialProfile a₀) (t : UnitAddCircle) q) 0 l ∧
      TendstoUniformly (fun i (s : ℝ) =>
        deriv (fun t : ℝ => opticalTransverseSliceCoeff (α i-axialProfile a₀) (t : UnitAddCircle) q) s) 0 l) :
    ∀ᶠ i in l, ∀ E : ℝ, ∃ k : Phase,
      ¬ PresentWithPotential (stationaryField (α i) (fun _ => C) 0) (potentialOperator V hV) k E := by
  let β (i : ι) := α i-axialProfile a₀
  have hp : SmoothPeriodicScalar (fun x => (axialProfile a₀ x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (axialProfile_smooth a₀ hper ha₀)
  have hβ (i : ι) : SmoothPeriodicScalar (fun x => (β i x : ℂ)) := by
    simp only [β,Pi.sub_apply,Complex.ofReal_sub]
    exact (hα i).sub hp
  apply eventually_exists_realOmission_with_transversePotential_of_fixedAxialOptical l C hCsym hc₀ hC a₀ ha₀ hper hpos
    α hα ha hB hFloor hBudget V hV htrans
  · intro q
    exact (tendstoUniformly_optical_circle_iff_real_lift l
      (fun i s => opticalTransverseSliceCoeff (β i) s q)).mpr (hC1 q).1
  · intro q
    exact (tendstoUniformly_opticalTransverseSlice_derivative_iff l β hβ q).mpr (hC1 q).2

end PeriodicAcoustic.Class39




