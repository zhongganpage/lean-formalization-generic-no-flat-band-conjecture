import PeriodicAcoustic.Class41FastAxialBounds
import PeriodicAcoustic.Class41FastOpticalMean

/-! Transport a jointly smooth fast profile through the fixed axial chart
before evaluating the winding. The scalar term uses the same fast mean. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class41

open Class39

attribute [local instance] circleHaarMeasureSpace

private def slowCoordinates {X : Type*} (x : Fin 4 → X) : Fin 3 → X :=
  fun i => x i.succ

private theorem slowCoordinates_projection (x : Fin 4 → ℝ) :
    slowCoordinates (fastTorusProjection x) = torusProjection (slowCoordinates x) := rfl

private theorem fastTorusProjection_cases (u : ℝ) (x : Phase) :
    fastTorusProjection (Fin.cases u x) = fastCirclePoint (torusProjection x) (u : UnitAddCircle) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rfl

private theorem smooth_slowCoordinates :
    ContDiff ℝ ∞ (slowCoordinates : (Fin 4 → ℝ) → Phase) :=
  contDiff_pi.mpr fun i => contDiff_apply ℝ ℝ i.succ

private theorem smooth_fastCases (T : (Fin 4 → ℝ) → Phase) (hT : ContDiff ℝ ∞ T) :
    ContDiff ℝ ∞ (fun x : Fin 4 → ℝ => (Fin.cases (x 0) (T x) : Fin 4 → ℝ)) := by
  apply contDiff_pi.mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [Fin.cases_zero] using
      (contDiff_apply ℝ ℝ (0 : Fin 4) : ContDiff ℝ ∞ fun x : Fin 4 → ℝ => x 0)
  · simp only [Fin.cases_succ]
    exact (contDiff_apply ℝ ℝ j).comp hT

/-- Extending the axial chart to the fast torus leaves the independent
fast circle fixed. -/
def opticalFastProfile (ψ : Fin 3 → Cell → ℝ) (J : Cell → ℝ)
    (β : UnitAddTorus (Fin 4) → ℝ) (x : UnitAddTorus (Fin 4)) : ℝ :=
  (J (displacementMap ψ (slowCoordinates x)))^2 *
    β (fastCirclePoint (displacementMap ψ (slowCoordinates x)) (x 0))

theorem opticalFastProfile_slice (ψ : Fin 3 → Cell → ℝ) (J : Cell → ℝ)
    (β : UnitAddTorus (Fin 4) → ℝ) (x : Cell) (u : UnitAddCircle) :
    opticalFastProfile ψ J β (fastCirclePoint x u) =
      axialOpticalTransportedProfile ψ J (fun y => β (fastCirclePoint y u)) x := rfl

theorem opticalFastProfile_smooth (ψ : Fin 3 → Cell → ℝ) (hψ : SmoothDisplacement ψ)
    (J : Cell → ℝ) (hJ : ContDiff ℝ ∞ (J ∘ torusProjection))
    (β : UnitAddTorus (Fin 4) → ℝ) (hβ : ContDiff ℝ ∞ (β ∘ fastTorusProjection)) :
    ContDiff ℝ ∞ (opticalFastProfile ψ J β ∘ fastTorusProjection) := by
  let T := displacementLift ψ ∘ slowCoordinates
  have hT : ContDiff ℝ ∞ T := hψ.lift.comp smooth_slowCoordinates
  have hJ' := hJ.comp hT
  have hβ' := hβ.comp (smooth_fastCases T hT)
  change ContDiff ℝ ∞ (fun x : Fin 4 → ℝ =>
    (J (displacementMap ψ (slowCoordinates (fastTorusProjection x))))^2 *
      β (fastCirclePoint (displacementMap ψ (slowCoordinates (fastTorusProjection x)))
        (fastTorusProjection x 0)))
  simp_rw [slowCoordinates_projection, ← displacementLift_descends]
  change ContDiff ℝ ∞ (fun x : Fin 4 → ℝ =>
    (J (torusProjection (T x)))^2 * β (fastCirclePoint (torusProjection (T x)) (x 0 : UnitAddCircle)))
  simp_rw [← fastTorusProjection_cases]
  exact hJ'.pow 2 |>.mul hβ'

theorem opticalFastProfile_winding
    {j : ℝ → ℝ} {C : AxialOpticalChart j} {J : Cell → ℝ}
    (D : AxialOpticalDisplacement C J) (β : UnitAddTorus (Fin 4) → ℝ) (N : ℕ) :
    (fun x : Cell => opticalFastProfile D.ψ J β (fastCirclePoint x (N • x 1))) =
      axialOpticalTransportedProfile D.ψ J (fun y => β (fastCirclePoint y (N • y 1))) := by
  funext x
  have h := D.inverse_transverse x (1 : Fin 3) (by decide)
  rw [opticalFastProfile_slice]
  simp only [axialOpticalTransportedProfile,h]

theorem opticalFastProfile_fastMeanZero
    (ψ : Fin 3 → Cell → ℝ) (J : Cell → ℝ) (β : UnitAddTorus (Fin 4) → ℝ)
    (hMean : ∀ x : Cell, (∫ u : UnitAddCircle, β (fastCirclePoint x u)) = 0) (x : Cell) :
    (∫ u : UnitAddCircle, opticalFastProfile ψ J β (fastCirclePoint x u)) = 0 := by
  simp_rw [opticalFastProfile_slice]
  exact axialOpticalTransportedProfile_preserves_fastMean ψ J _ hMean x

/-- The scalar density term is formed using the derivative in the slow
axial coordinate and the fixed half-density. -/
def fastDensityCorrection (β : UnitAddTorus (Fin 4) → ℝ) (f : Cell → ℝ)
    (x : UnitAddTorus (Fin 4)) : ℝ :=
  (fastAxialDerivative β x * realCoordinateDeriv 0 f (slowCoordinates x) +
    β x * realCoordinateDeriv 0 (realCoordinateDeriv 0 f) (slowCoordinates x)) /
      f (slowCoordinates x)

theorem fastDensityCorrection_slice (β : UnitAddTorus (Fin 4) → ℝ)
    (f : Cell → ℝ) (x : Cell) (u : UnitAddCircle) :
    fastDensityCorrection β f (fastCirclePoint x u) =
      axialDensityCorrection (fun y => β (fastCirclePoint y u)) f x := by
  simp only [fastDensityCorrection,axialDensityCorrection,realCoordinateDeriv_fastCircleSlice]
  rfl

theorem fastDensityCorrection_winding (β : UnitAddTorus (Fin 4) → ℝ)
    (f : Cell → ℝ) (N : ℕ) :
    (fun x : Cell => fastDensityCorrection β f (fastCirclePoint x (N • x 1))) =
      axialDensityCorrection (fun x : Cell => β (fastCirclePoint x (N • x 1))) f := by
  funext x
  simp only [fastDensityCorrection,axialDensityCorrection,realCoordinateDeriv_fastWinding]
  rfl

private theorem smooth_slowPullback (g : Cell → ℝ)
    (hg : SmoothPeriodicScalar (fun x => (g x : ℂ))) :
    ContDiff ℝ ∞ (fun x : Fin 4 → ℝ => g (slowCoordinates (fastTorusProjection x))) := by
  have hgR : ContDiff ℝ ∞ (g ∘ torusProjection) := by
    simpa only [Function.comp_def,Complex.reCLM_apply,Complex.ofReal_re] using
      Complex.reCLM.contDiff.comp hg
  simp_rw [slowCoordinates_projection]
  exact hgR.comp smooth_slowCoordinates

theorem fastDensityCorrection_smooth
    (β : UnitAddTorus (Fin 4) → ℝ) (hβ : ContDiff ℝ ∞ (β ∘ fastTorusProjection))
    (f : Cell → ℝ) (hf : SmoothPeriodicScalar (fun x => (f x : ℂ))) (hpos : ∀ x, 0 < f x) :
    ContDiff ℝ ∞ (fastDensityCorrection β f ∘ fastTorusProjection) := by
  have h₁ : SmoothPeriodicScalar (fun x => (realCoordinateDeriv 0 f x : ℂ)) :=
    coordinateDeriv_ofReal f hf 0 ▸ hf.coordinateDerivative 0
  have h₂ : SmoothPeriodicScalar (fun x => (realCoordinateDeriv 0 (realCoordinateDeriv 0 f) x : ℂ)) :=
    coordinateDeriv_ofReal (realCoordinateDeriv 0 f) h₁ 0 ▸ h₁.coordinateDerivative 0
  exact ((fastAxialDerivative_smooth hβ).mul (smooth_slowPullback _ h₁) |>.add
    (hβ.mul (smooth_slowPullback _ h₂))).div (smooth_slowPullback _ hf) (fun _ => (hpos _).ne')

theorem fastDensityCorrection_fastMeanZero
    (β : UnitAddTorus (Fin 4) → ℝ) (hβ : ContDiff ℝ ∞ (β ∘ fastTorusProjection))
    (hMean : ∀ x : Cell, (∫ u : UnitAddCircle, β (fastCirclePoint x u)) = 0)
    (f : Cell → ℝ) (x : Cell) :
    (∫ u : UnitAddCircle, fastDensityCorrection β f (fastCirclePoint x u)) = 0 := by
  have hpoint (y : Cell) : Continuous (fastCirclePoint y) := by
    apply continuous_pi
    exact Fin.cases continuous_id (fun _ => continuous_const)
  have hC := fastTorusProjection_quotient.continuous_iff.mpr hβ.continuous
  have hD := fastTorusProjection_quotient.continuous_iff.mpr (fastAxialDerivative_smooth hβ).continuous
  obtain ⟨M,_,hM,_⟩ := exists_fastAxialDerivativesBounded hβ 1
  simp_rw [fastDensityCorrection_slice]
  refine axialDensityCorrection_preserves_fastMean (fun u y => β (fastCirclePoint y u)) f
    (fastCircleSlice_smooth hβ) (fun y => hC.comp (hpoint y)) (fun y => ?_)
    (fun u y => hM u 1 le_rfl y) hMean x
  simp_rw [realCoordinateDeriv_fastCircleSlice]
  exact hD.comp (hpoint y)

/-- Both normalized perturbations remain smooth zero-mean four-torus
profiles and their windings are the exact physical optical correction. -/
theorem fixedAxialOptical_normalized_fastProfiles
    (a₀ : ℝ → ℝ) (ha₀ : ContDiff ℝ ∞ a₀) (hper : Function.Periodic a₀ 1)
    (hpos : ∀ t, 0 < a₀ t)
    (β : UnitAddTorus (Fin 4) → ℝ) (hβ : ContDiff ℝ ∞ (β ∘ fastTorusProjection))
    (hMean : ∀ x : Cell, (∫ u : UnitAddCircle, β (fastCirclePoint x u)) = 0) :
    let Ch := fixedAxialOpticalDisplacement a₀ ha₀ hper hpos
    let J := axialProfile (opticalJacobian a₀ (fun _ => 1))
    let f := axialOpticalHalfDensity Ch.ψ J
    let d := opticalFastProfile Ch.ψ J β
    let U := fastDensityCorrection d f
    ContDiff ℝ ∞ (d ∘ fastTorusProjection) ∧
      ContDiff ℝ ∞ (U ∘ fastTorusProjection) ∧
      (∀ x : Cell, (∫ u : UnitAddCircle, d (fastCirclePoint x u)) = 0) ∧
      (∀ x : Cell, (∫ u : UnitAddCircle, U (fastCirclePoint x u)) = 0) ∧
      ∀ N : ℕ,
        let dN := axialOpticalTransportedProfile Ch.ψ J (fun y => β (fastCirclePoint y (N • y 1)))
        (fun x : Cell => d (fastCirclePoint x (N • x 1))) = dN ∧
        (fun x : Cell => U (fastCirclePoint x (N • x 1))) = axialDensityCorrection dN f := by
  dsimp only
  let Ch := fixedAxialOpticalDisplacement a₀ ha₀ hper hpos
  let j := opticalJacobian a₀ (fun _ => 1)
  let J := axialProfile j
  let f := axialOpticalHalfDensity Ch.ψ J
  let d := opticalFastProfile Ch.ψ J β
  have hjper := opticalJacobian_periodic a₀ (fun _ => 1) hper (fun _ => rfl)
  have hjs := opticalJacobian_smooth a₀ (fun _ => 1) ha₀ contDiff_const hpos (fun _ => zero_lt_one)
  have hjpos := opticalJacobian_pos a₀ (fun _ => 1) ha₀.continuous continuous_const hpos (fun _ => zero_lt_one)
  have hJs := axialProfile_smooth j hjper hjs
  have hJpos := axialProfile_positive j hjpos
  have hfs := axialOpticalHalfDensity_smooth Ch.ψ Ch.smooth_inverse J hJs hJpos
  have hfpos := axialOpticalHalfDensity_pos Ch.ψ J hJpos
  have hds := opticalFastProfile_smooth Ch.ψ Ch.smooth_inverse J hJs β hβ
  have hdm := opticalFastProfile_fastMeanZero Ch.ψ J β hMean
  refine ⟨hds,fastDensityCorrection_smooth d hds f hfs hfpos,hdm,
    fastDensityCorrection_fastMeanZero d hds hdm f,?_⟩
  intro N
  have hEq := opticalFastProfile_winding Ch β N
  exact ⟨hEq,(fastDensityCorrection_winding d f N).trans
    (congrArg (fun g => axialDensityCorrection g f) hEq)⟩

end PeriodicAcoustic.Class41
