import PeriodicAcoustic.Class45AxialBudget
import PeriodicAcoustic.Class45FastWindingApproximation
import PeriodicAcoustic.Class41FastOpticalMean

/-! The fixed axial optical chart transforms the two independent fast
profiles without changing the sampled transverse windings. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class45

open Class39 Class41 Class43

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private def slowCoordinates {X : Type*} (x : (Fin 2 ⊕ Fin 3) → X) : Fin 3 → X :=
  fun i => x (Sum.inr i)

private theorem smooth_slowCoordinates :
    ContDiff ℝ ∞ (slowCoordinates : ((Fin 2 ⊕ Fin 3) → ℝ) → Phase) :=
  contDiff_pi.mpr fun i => contDiff_apply ℝ ℝ (Sum.inr i)

/-- Transport the slow variables, with both independent fast variables
fixed. The Jacobian factor belongs to the axial coefficient. -/
def opticalCompensatedFastProfile (ψ : Fin 3 → Cell → ℝ) (J : Cell → ℝ)
    (β : TransverseFastCell → ℝ) (x : TransverseFastCell) : ℝ :=
  (J (displacementMap ψ (slowCoordinates x)))^2 *
    β (transverseFastPoint (displacementMap ψ (slowCoordinates x)) (x ∘ Sum.inl))

theorem opticalCompensatedFastProfile_smooth
    (ψ : Fin 3 → Cell → ℝ) (hψ : SmoothDisplacement ψ)
    (J : Cell → ℝ) (hJ : ContDiff ℝ ∞ (J ∘ torusProjection))
    (β : TransverseFastCell → ℝ) (hβ : ContDiff ℝ ∞ (β ∘ transverseFastProjection)) :
    ContDiff ℝ ∞ (opticalCompensatedFastProfile ψ J β ∘ transverseFastProjection) := by
  let T := displacementLift ψ ∘ slowCoordinates
  let P (x : (Fin 2 ⊕ Fin 3) → ℝ) : (Fin 2 ⊕ Fin 3) → ℝ := Sum.elim (x ∘ Sum.inl) (T x)
  have hT := hψ.lift.comp smooth_slowCoordinates
  have hP : ContDiff ℝ ∞ P := by
    apply contDiff_pi.mpr
    intro i
    cases i with
    | inl j => exact contDiff_apply ℝ ℝ (Sum.inl j)
    | inr j => exact (contDiff_apply ℝ ℝ j).comp hT
  have hS (x : (Fin 2 ⊕ Fin 3) → ℝ) :
      slowCoordinates (transverseFastProjection x) = torusProjection (slowCoordinates x) := rfl
  have hPt (x : (Fin 2 ⊕ Fin 3) → ℝ) : transverseFastProjection (P x) =
      transverseFastPoint (torusProjection (T x)) (transverseFastProjection x ∘ Sum.inl) := by
    funext i
    cases i <;> rfl
  change ContDiff ℝ ∞ fun x => (J (displacementMap ψ (slowCoordinates (transverseFastProjection x))))^2 *
    β (transverseFastPoint (displacementMap ψ (slowCoordinates (transverseFastProjection x)))
      (transverseFastProjection x ∘ Sum.inl))
  simp_rw [hS,← displacementLift_descends]
  change ContDiff ℝ ∞ fun x => (J (torusProjection (T x)))^2 *
    β (transverseFastPoint (torusProjection (T x)) (transverseFastProjection x ∘ Sum.inl))
  simp_rw [← hPt]
  exact ((hJ.comp hT).pow 2).mul (hβ.comp hP)

theorem opticalCompensatedFastProfile_sample
    {j : ℝ → ℝ} {C : AxialOpticalChart j} {J : Cell → ℝ}
    (D : AxialOpticalDisplacement C J) (β : TransverseFastCell → ℝ) (N M : ℕ) (k : ℤ) :
    (fun x => opticalCompensatedFastProfile D.ψ J β (compensatedFastPoint N M k x)) =
      axialOpticalTransportedProfile D.ψ J (fun x => β (compensatedFastPoint N M k x)) := by
  funext x
  have hx := D.inverse_transverse x (1 : Fin 3) (by decide)
  have hz := D.inverse_transverse x (2 : Fin 3) (by decide)
  change J (displacementMap D.ψ x)^2 *
    β (transverseFastPoint (displacementMap D.ψ x) ![N • x 1+k • x 2,M • x 2]) = _
  simp only [axialOpticalTransportedProfile,compensatedFastPoint,hx,hz]

theorem opticalCompensatedFastProfile_fastMeanZero
    (ψ : Fin 3 → Cell → ℝ) (J : Cell → ℝ) (β : TransverseFastCell → ℝ)
    (hMean : ∀ (x : Cell) (v : UnitAddCircle), (∫ u : UnitAddCircle, β (transverseFastPoint x ![u,v])) = 0)
    (x : Cell) (v : UnitAddCircle) :
    (∫ u : UnitAddCircle, opticalCompensatedFastProfile ψ J β (transverseFastPoint x ![u,v])) = 0 := by
  change (∫ u : UnitAddCircle, J (displacementMap ψ x)^2 *
    β (transverseFastPoint (displacementMap ψ x) ![u,v])) = 0
  rw [integral_const_mul,hMean,mul_zero]

/-- The scalar half-density correction differentiates only the slow
axial variable, with both fast phases held fixed. -/
def compensatedFastDensityCorrection (β : TransverseFastCell → ℝ) (f : Cell → ℝ)
    (x : TransverseFastCell) : ℝ :=
  (transverseFastAxialDerivative β x * realCoordinateDeriv 0 f (slowCoordinates x) +
    β x * realCoordinateDeriv 0 (realCoordinateDeriv 0 f) (slowCoordinates x)) / f (slowCoordinates x)

theorem compensatedFastDensityCorrection_sample (β : TransverseFastCell → ℝ)
    (f : Cell → ℝ) (N M : ℕ) (k : ℤ) :
    (fun x => compensatedFastDensityCorrection β f (compensatedFastPoint N M k x)) =
      axialDensityCorrection (fun x => β (compensatedFastPoint N M k x)) f := by
  funext x
  simp only [compensatedFastDensityCorrection,axialDensityCorrection,realCoordinateDeriv_compensatedWinding]
  rfl

private theorem smooth_slowPullback (g : Cell → ℝ)
    (hg : SmoothPeriodicScalar (fun x => (g x : ℂ))) :
    ContDiff ℝ ∞ (fun x => g (slowCoordinates (transverseFastProjection x))) := by
  have hgR : ContDiff ℝ ∞ (g ∘ torusProjection) := by
    simpa only [Function.comp_def,Complex.reCLM_apply,Complex.ofReal_re] using
      Complex.reCLM.contDiff.comp hg
  exact hgR.comp smooth_slowCoordinates

theorem compensatedFastDensityCorrection_smooth
    (β : TransverseFastCell → ℝ) (hβ : ContDiff ℝ ∞ (β ∘ transverseFastProjection))
    (f : Cell → ℝ) (hf : SmoothPeriodicScalar (fun x => (f x : ℂ))) (hpos : ∀ x, 0 < f x) :
    ContDiff ℝ ∞ (compensatedFastDensityCorrection β f ∘ transverseFastProjection) := by
  have h₁ : SmoothPeriodicScalar (fun x => (realCoordinateDeriv 0 f x : ℂ)) :=
    coordinateDeriv_ofReal f hf 0 ▸ hf.coordinateDerivative 0
  have h₂ : SmoothPeriodicScalar (fun x => (realCoordinateDeriv 0 (realCoordinateDeriv 0 f) x : ℂ)) :=
    coordinateDeriv_ofReal (realCoordinateDeriv 0 f) h₁ 0 ▸ h₁.coordinateDerivative 0
  exact ((transverseFastAxialDerivative_smooth hβ).mul (smooth_slowPullback _ h₁) |>.add
    (hβ.mul (smooth_slowPullback _ h₂))).div (smooth_slowPullback _ hf) (fun _ => (hpos _).ne')

theorem compensatedFastDensityCorrection_fastMeanZero
    (β : TransverseFastCell → ℝ) (hβ : ContDiff ℝ ∞ (β ∘ transverseFastProjection))
    (hMean : ∀ (x : Cell) (v : UnitAddCircle), (∫ u : UnitAddCircle, β (transverseFastPoint x ![u,v])) = 0)
    (f : Cell → ℝ) (x : Cell) (v : UnitAddCircle) :
    (∫ u : UnitAddCircle, compensatedFastDensityCorrection β f (transverseFastPoint x ![u,v])) = 0 := by
  have hPoint (y : Cell) : Continuous (fun u : UnitAddCircle => transverseFastPoint y ![u,v]) := by
    apply continuous_pi
    intro i
    cases i with
    | inl j => fin_cases j <;> first | exact continuous_id | exact continuous_const
    | inr j => exact continuous_const
  have hC := transverseFastProjection_quotient.continuous_iff.mpr hβ.continuous
  have hD := transverseFastProjection_quotient.continuous_iff.mpr (transverseFastAxialDerivative_smooth hβ).continuous
  obtain ⟨K,_,hK,_⟩ := exists_transverseFastAxialDerivativesBounded hβ 1
  have hEq (u : UnitAddCircle) : compensatedFastDensityCorrection β f (transverseFastPoint x ![u,v]) =
      axialDensityCorrection (fun y => β (transverseFastPoint y ![u,v])) f x := by
    simp only [compensatedFastDensityCorrection,axialDensityCorrection,realCoordinateDeriv_transverseFastSlice]
    rfl
  simp_rw [hEq]
  refine axialDensityCorrection_preserves_fastMean (B := K) (fun u y => β (transverseFastPoint y ![u,v])) f
    (fun u => transverseFastSlice_smooth hβ ![u,v]) (fun y => hC.comp (hPoint y)) (fun y => ?_)
    (fun u y => ?_) (fun y => hMean y v) x
  · simp_rw [realCoordinateDeriv_transverseFastSlice]
    exact hD.comp (hPoint y)
  · rw [realCoordinateDeriv_transverseFastSlice]
    simpa only [Function.iterate_one] using hK 1 le_rfl (transverseFastPoint y ![u,v])

/-- The actual normalized axial and scalar perturbations both have
fixed smooth symbols on the five-torus and zero first fast mean. -/
theorem fixedAxialOptical_normalized_compensatedFastProfiles
    (a₀ : ℝ → ℝ) (ha₀ : ContDiff ℝ ∞ a₀) (hper : Function.Periodic a₀ 1)
    (hpos : ∀ t, 0 < a₀ t)
    (β : TransverseFastCell → ℝ) (hβ : ContDiff ℝ ∞ (β ∘ transverseFastProjection))
    (hMean : ∀ (x : Cell) (v : UnitAddCircle), (∫ u : UnitAddCircle, β (transverseFastPoint x ![u,v])) = 0) :
    let Ch := fixedAxialOpticalDisplacement a₀ ha₀ hper hpos
    let J := axialProfile (opticalJacobian a₀ (fun _ => 1))
    let f := axialOpticalHalfDensity Ch.ψ J
    let d := opticalCompensatedFastProfile Ch.ψ J β
    let U := compensatedFastDensityCorrection d f
    ContDiff ℝ ∞ (d ∘ transverseFastProjection) ∧
      ContDiff ℝ ∞ (U ∘ transverseFastProjection) ∧
      (∀ (x : Cell) (v : UnitAddCircle), (∫ u : UnitAddCircle, d (transverseFastPoint x ![u,v])) = 0) ∧
      (∀ (x : Cell) (v : UnitAddCircle), (∫ u : UnitAddCircle, U (transverseFastPoint x ![u,v])) = 0) ∧
      ∀ (N M : ℕ) (k : ℤ),
        let dNM := axialOpticalTransportedProfile Ch.ψ J (fun x => β (compensatedFastPoint N M k x))
        (fun x => d (compensatedFastPoint N M k x)) = dNM ∧
        (fun x => U (compensatedFastPoint N M k x)) = axialDensityCorrection dNM f := by
  dsimp only
  let Ch := fixedAxialOpticalDisplacement a₀ ha₀ hper hpos
  let j := opticalJacobian a₀ (fun _ => 1)
  let J := axialProfile j
  let f := axialOpticalHalfDensity Ch.ψ J
  let d := opticalCompensatedFastProfile Ch.ψ J β
  have hjper := opticalJacobian_periodic a₀ (fun _ => 1) hper (fun _ => rfl)
  have hjs := opticalJacobian_smooth a₀ (fun _ => 1) ha₀ contDiff_const hpos (fun _ => zero_lt_one)
  have hjpos := opticalJacobian_pos a₀ (fun _ => 1) ha₀.continuous continuous_const hpos (fun _ => zero_lt_one)
  have hJs := axialProfile_smooth j hjper hjs
  have hJpos := axialProfile_positive j hjpos
  have hfs := axialOpticalHalfDensity_smooth Ch.ψ Ch.smooth_inverse J hJs hJpos
  have hfpos := axialOpticalHalfDensity_pos Ch.ψ J hJpos
  have hds := opticalCompensatedFastProfile_smooth Ch.ψ Ch.smooth_inverse J hJs β hβ
  have hdm := opticalCompensatedFastProfile_fastMeanZero Ch.ψ J β hMean
  refine ⟨hds,compensatedFastDensityCorrection_smooth d hds f hfs hfpos,hdm,
    compensatedFastDensityCorrection_fastMeanZero d hds hdm f,?_⟩
  intro N M k
  have hEq := opticalCompensatedFastProfile_sample Ch β N M k
  exact ⟨hEq,(compensatedFastDensityCorrection_sample d f N M k).trans
    (congrArg (fun g => axialDensityCorrection g f) hEq)⟩

end PeriodicAcoustic.Class45
