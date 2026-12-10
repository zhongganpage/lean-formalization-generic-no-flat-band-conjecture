import PeriodicAcoustic.Class44AxialNormalizationWeights
import PeriodicAcoustic.Class44AxialWeightedPullback
import PeriodicAcoustic.Class44FirstOpticalProfileLevels
import PeriodicAcoustic.Class44VerticalLevelsShell

/-! The mixed derivative and fixed optical mode hypotheses of Class 44
give vertical levels for the actual doubly normalized profiles. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped ContDiff Topology

namespace PeriodicAcoustic.Class44

open Class37 Class39 Class41 Class43

/-- The first transverse Fourier coefficient on a slice of fixed axial
and last transverse coordinates, expressed in the first optical chart. -/
def firstOpticalMixedMode {Jx : ℝ → ℝ} (C : AxialOpticalChart Jx)
    (β : Cell → ℝ) (a k : ℕ) (h : ℤ) (p : UnitAddCircle × UnitAddCircle) : ℂ :=
  fourierCoeff (fun X : UnitAddCircle =>
    (firstOpticalTransport C (firstOpticalMixedDerivative β a k) ![p.1,X,p.2] : ℂ)) h

set_option maxHeartbeats 3000000 in
/-- The actual principal and scalar correction profiles produced by
the two optical maps meet the Level 0 through 3 requirements. Their
fixed modes use only the two input axial derivative levels. -/
theorem exists_doubleOpticalProfileVerticalLevels
    {ι : Type*} (l : Filter ι) {Jx : ℝ → ℝ} (C : AxialOpticalChart Jx)
    (a₀ : ℝ → ℝ) (ha₀ : ContDiff ℝ ∞ a₀) (hper : Function.Periodic a₀ 1)
    (hpos : ∀ t, 0 < a₀ t) (β : ι → Cell → ℝ)
    (hβ : ∀ i, SmoothPeriodicScalar (fun x => (β i x : ℂ)))
    {M : ℝ} (hB : ∀ i (a : Fin 2) (k : Fin 4) x,
      |firstOpticalMixedDerivative (β i) a.val k.val x| ≤ M)
    (hVan : ∀ (a : Fin 2) (k : Fin 3) (h : ℤ), TendstoUniformly
      (fun i p => firstOpticalMixedMode C (β i) a.val k.val h p) 0 l) :
    let T := fixedAxialOpticalDisplacement a₀ ha₀ hper hpos
    let J := axialProfile (opticalJacobian a₀ (fun _ => 1))
    let g (i : ι) := axialOpticalTransportedProfile T.ψ J (firstOpticalTransport C (β i))
    let U (i : ι) := axialDensityCorrection (g i) (axialOpticalHalfDensity T.ψ J)
    (∀ i, SmoothPeriodicScalar (fun x => (g i x : ℂ))) ∧
    (∀ i, SmoothPeriodicScalar (fun x => (U i x : ℂ))) ∧
    Nonempty (ProfileVerticalLevels l g × ProfileVerticalLevels l U) := by
  let T := fixedAxialOpticalDisplacement a₀ ha₀ hper hpos
  let j := opticalJacobian a₀ (fun _ => 1)
  let J := axialProfile j
  let f := axialOpticalHalfDensity T.ψ J
  let α (i : ι) := firstOpticalTransport C (β i)
  let g (i : ι) := axialOpticalTransportedProfile T.ψ J (α i)
  let U (i : ι) := axialDensityCorrection (g i) f
  have hjper := opticalJacobian_periodic a₀ (fun _ => 1) hper (fun _ => rfl)
  have hj := opticalJacobian_smooth a₀ (fun _ => 1) ha₀ contDiff_const hpos (fun _ => zero_lt_one)
  have hjpos := opticalJacobian_pos a₀ (fun _ => 1) ha₀.continuous continuous_const hpos (fun _ => zero_lt_one)
  have hJs := axialProfile_smooth j hjper hj
  have hJpos := axialProfile_positive j hjpos
  have hfs := axialOpticalHalfDensity_smooth T.ψ T.smooth_inverse J hJs hJpos
  have hfpos := axialOpticalHalfDensity_pos T.ψ J hJpos
  have hα (i : ι) := firstOpticalTransport_smooth C (hβ i)
  have hg (i : ι) : SmoothPeriodicScalar (fun x => (g i x : ℂ)) :=
    axialOpticalTransportedProfile_smooth T.ψ T.smooth_inverse J (α i) hJs (hα i)
  have hU (i : ι) : SmoothPeriodicScalar (fun x => (U i x : ℂ)) :=
    axialDensityCorrection_smooth (g i) f (hg i) hfs hfpos
  obtain ⟨wA,wU,wD,q,hcA,hcU,hcD,hcq,hWeight⟩ :=
    exists_fixedAxialOptical_normalizedSliceWeights a₀ ha₀ hper hpos
  let W_A : C(UnitAddCircle,ℂ) := ⟨fun u => (wA u : ℂ), Complex.continuous_ofReal.comp hcA⟩
  let W_U : C(UnitAddCircle,ℂ) := ⟨fun u => (wU u : ℂ), Complex.continuous_ofReal.comp hcU⟩
  let W_D : C(UnitAddCircle,ℂ) := ⟨fun u => (wD u : ℂ), Complex.continuous_ofReal.comp hcD⟩
  let Q : C(UnitAddCircle,UnitAddCircle) := ⟨q,hcq⟩
  let P (a : Fin 2) (i : ι) (k : Fin 4) := firstOpticalMixedLevel C (β i) (hβ i) a.val k.val
  have hPD (a : Fin 2) (i : ι) (k : Fin 3) (u X : UnitAddCircle) (t : ℝ) :
      HasDerivAt (fun v : ℝ => P a i k.castSucc ![u,X,(v : UnitAddCircle)])
        (P a i k.succ ![u,X,(t : UnitAddCircle)]) t :=
    firstOpticalMixedLevel_hasDerivAt C (β i) (hβ i) a.val k.val u X t
  have hPB (a : Fin 2) (i : ι) (k : Fin 4) (x : Cell) : ‖P a i k x‖ ≤ M :=
    firstOpticalMixedLevel_bound C (β i) (hβ i) a.val k.val (hB i a k) x
  have hPV (a : Fin 2) (h : ℤ) (k : Fin 3) :
      TendstoUniformly (fun i p => firstTransverseMode (P a i k.castSucc) h p) 0 l := by
    simpa only [P,firstTransverseMode,firstOpticalMixedLevel_apply,firstOpticalMixedMode,Fin.val_castSucc]
      using hVan a k h
  let gL (i : ι) (k : Fin 4) := axialWeightedPullback W_A Q (P 0 i k)
  let uL (i : ι) (k : Fin 4) :=
    axialWeightedPullback W_U Q (P 0 i k) + axialWeightedPullback W_D Q (P 1 i k)
  obtain ⟨hgD,hgB,hgV⟩ := axialWeightedPullback_profiles l W_A Q (P 0) (fun _ => M)
    (hPD 0) (hPB 0) (hPV 0)
  obtain ⟨hUD,hUB,hUV⟩ := axialWeightedPullback_profiles l W_U Q (P 0) (fun _ => M)
    (hPD 0) (hPB 0) (hPV 0)
  obtain ⟨hDD,hDB,hDV⟩ := axialWeightedPullback_profiles l W_D Q (P 1) (fun _ => M)
    (hPD 1) (hPB 1) (hPV 1)
  have hWeight' (i : ι) (x : Cell) :
      g i x = wA (x 0)*α i ![q (x 0),x 1,x 2] ∧
      U i x = wU (x 0)*α i ![q (x 0),x 1,x 2] +
        wD (x 0)*realCoordinateDeriv 0 (α i) ![q (x 0),x 1,x 2] := by
    have hx : axialCirclePoint (x 0) (transversePoint x) = x := by
      funext a
      refine Fin.cases ?_ (fun _ => ?_) a <;> rfl
    have hy : axialCirclePoint (q (x 0)) (transversePoint x) = ![q (x 0),x 1,x 2] := by
      funext a
      fin_cases a <;> rfl
    have h := hWeight (α i) (hα i) (x 0) (transversePoint x)
    change g i (axialCirclePoint (x 0) (transversePoint x)) = wA (x 0)*α i
      (axialCirclePoint (q (x 0)) (transversePoint x)) ∧
      U i (axialCirclePoint (x 0) (transversePoint x)) =
        wU (x 0)*α i (axialCirclePoint (q (x 0)) (transversePoint x)) +
        wD (x 0)*realCoordinateDeriv 0 (α i) (axialCirclePoint (q (x 0)) (transversePoint x)) at h
    simpa only [hx,hy] using h
  have hg0 (i : ι) (x : Cell) : gL i 0 x = (g i x : ℂ) := by
    change (wA (x 0) : ℂ) * (α i ![q (x 0),x 1,x 2] : ℂ) = (g i x : ℂ)
    have hG := congrArg Complex.ofReal (hWeight' i x).1
    simpa only [Complex.ofReal_mul] using hG.symm
  have hu0 (i : ι) (x : Cell) : uL i 0 x = (U i x : ℂ) := by
    change (wU (x 0) : ℂ) * (α i ![q (x 0),x 1,x 2] : ℂ) +
      (wD (x 0) : ℂ) * (realCoordinateDeriv 0 (α i) ![q (x 0),x 1,x 2] : ℂ) = (U i x : ℂ)
    have hU := congrArg Complex.ofReal (hWeight' i x).2
    simpa only [Complex.ofReal_mul,Complex.ofReal_add] using hU.symm
  refine ⟨hg,hU,⟨⟨⟨gL,fun _ => ‖W_A‖*M,hg0,hgD,hgB,hgV⟩,
    ⟨uL,fun _ => ‖W_U‖*M+‖W_D‖*M,hu0,?_,?_,?_⟩⟩⟩⟩
  · intro i k u X t
    exact (hUD i k u X t).add (hDD i k u X t)
  · intro i k x
    exact (norm_add_le _ _).trans (add_le_add (hUB i k x) (hDB i k x))
  · intro h k
    exact tendstoUniformly_firstTransverseMode_add l _ _ h (hUV h k) (hDV h k)

end PeriodicAcoustic.Class44
