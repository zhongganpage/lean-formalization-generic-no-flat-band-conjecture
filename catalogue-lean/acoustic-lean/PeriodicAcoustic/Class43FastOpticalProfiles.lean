import PeriodicAcoustic.Class43FastAxialBounds
import PeriodicAcoustic.Class41LayeredAxialOptical
import PeriodicAcoustic.Class41FastOpticalMean

/-! The fixed axial chart preserves the two independent fast coordinates.
Both the transported principal difference and its density correction
retain zero fast mean and give the exact wound physical profiles. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class43

open Class39

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private def slowCoordinates {X : Type*} (x : (Fin 2 ⊕ Fin 3) → X) : Fin 3 → X :=
  fun i => x (Sum.inr i)

private theorem slowCoordinates_projection (x : (Fin 2 ⊕ Fin 3) → ℝ) :
    slowCoordinates (transverseFastProjection x) = torusProjection (slowCoordinates x) := rfl

private theorem transverseFastProjection_sum (u : Fin 2 → ℝ) (x : Phase) :
    transverseFastProjection (Sum.elim u x) =
      transverseFastPoint (torusProjection x) (fun j => (u j : UnitAddCircle)) := by
  funext i
  cases i <;> rfl

private theorem smooth_slowCoordinates :
    ContDiff ℝ ∞ (slowCoordinates : ((Fin 2 ⊕ Fin 3) → ℝ) → Phase) :=
  contDiff_pi.mpr fun i => contDiff_apply ℝ ℝ (Sum.inr i)

private theorem smooth_preserveFast (T : ((Fin 2 ⊕ Fin 3) → ℝ) → Phase) (hT : ContDiff ℝ ∞ T) :
    ContDiff ℝ ∞ (fun x : (Fin 2 ⊕ Fin 3) → ℝ => Sum.elim (x ∘ Sum.inl) (T x)) := by
  apply contDiff_pi.mpr
  intro i
  cases i with
  | inl j => exact contDiff_apply ℝ ℝ (Sum.inl j)
  | inr j =>
    simp only [Sum.elim_inr]
    exact (contDiff_apply ℝ ℝ j).comp hT

/-- The optical chart acts on the slow axial variable. The fast
coordinates remain independent until the winding is evaluated. -/
def opticalTransverseFastProfile (ψ : Fin 3 → Cell → ℝ) (J : Cell → ℝ)
    (β : TransverseFastCell → ℝ) (x : TransverseFastCell) : ℝ :=
  (J (displacementMap ψ (slowCoordinates x)))^2 *
    β (transverseFastPoint (displacementMap ψ (slowCoordinates x)) (x ∘ Sum.inl))

theorem opticalTransverseFastProfile_slice (ψ : Fin 3 → Cell → ℝ) (J : Cell → ℝ)
    (β : TransverseFastCell → ℝ) (x : Cell) (u : TransverseCell) :
    opticalTransverseFastProfile ψ J β (transverseFastPoint x u) =
      axialOpticalTransportedProfile ψ J (fun y => β (transverseFastPoint y u)) x := rfl

theorem opticalTransverseFastProfile_smooth (ψ : Fin 3 → Cell → ℝ) (hψ : SmoothDisplacement ψ)
    (J : Cell → ℝ) (hJ : ContDiff ℝ ∞ (J ∘ torusProjection))
    (β : TransverseFastCell → ℝ) (hβ : ContDiff ℝ ∞ (β ∘ transverseFastProjection)) :
    ContDiff ℝ ∞ (opticalTransverseFastProfile ψ J β ∘ transverseFastProjection) := by
  let T := displacementLift ψ ∘ slowCoordinates
  have hT : ContDiff ℝ ∞ T := hψ.lift.comp smooth_slowCoordinates
  have hJ' := hJ.comp hT
  have hβ' := hβ.comp (smooth_preserveFast T hT)
  change ContDiff ℝ ∞ (fun x : (Fin 2 ⊕ Fin 3) → ℝ =>
    (J (displacementMap ψ (slowCoordinates (transverseFastProjection x))))^2 *
      β (transverseFastPoint (displacementMap ψ (slowCoordinates (transverseFastProjection x)))
        (transverseFastProjection x ∘ Sum.inl)))
  simp_rw [slowCoordinates_projection, ← displacementLift_descends]
  change ContDiff ℝ ∞ (fun x : (Fin 2 ⊕ Fin 3) → ℝ =>
    (J (torusProjection (T x)))^2 *
      β (transverseFastPoint (torusProjection (T x)) (fun j => (x (Sum.inl j) : UnitAddCircle))))
  simp_rw [← transverseFastProjection_sum]
  exact (hJ'.pow 2).mul hβ'

theorem opticalTransverseFastProfile_winding
    {j : ℝ → ℝ} {C : AxialOpticalChart j} {J : Cell → ℝ}
    (D : AxialOpticalDisplacement C J) (β : TransverseFastCell → ℝ) (N : ℕ) :
    (fun x : Cell => opticalTransverseFastProfile D.ψ J β
      (transverseFastPoint x (N • transversePoint x))) =
        axialOpticalTransportedProfile D.ψ J
          (fun y => β (transverseFastPoint y (N • transversePoint y))) := by
  funext x
  have h : transversePoint (displacementMap D.ψ x) = transversePoint x := by
    funext i
    exact D.inverse_transverse x i.succ (Fin.succ_ne_zero i)
  rw [opticalTransverseFastProfile_slice]
  simp only [axialOpticalTransportedProfile, h]

theorem opticalTransverseFastProfile_fastMeanZero
    (ψ : Fin 3 → Cell → ℝ) (J : Cell → ℝ) (β : TransverseFastCell → ℝ)
    (hMean : ∀ x : Cell, (∫ u : TransverseCell, β (transverseFastPoint x u)) = 0) (x : Cell) :
    (∫ u : TransverseCell, opticalTransverseFastProfile ψ J β (transverseFastPoint x u)) = 0 := by
  simp only [opticalTransverseFastProfile_slice, axialOpticalTransportedProfile,
    integral_const_mul, hMean, mul_zero]

/-- The density correction uses the slow axial derivative and the same fixed half-density. -/
def transverseFastDensityCorrection (β : TransverseFastCell → ℝ) (f : Cell → ℝ)
    (x : TransverseFastCell) : ℝ :=
  (transverseFastAxialDerivative β x * realCoordinateDeriv 0 f (slowCoordinates x) +
    β x * realCoordinateDeriv 0 (realCoordinateDeriv 0 f) (slowCoordinates x)) /
      f (slowCoordinates x)

theorem transverseFastDensityCorrection_slice (β : TransverseFastCell → ℝ)
    (f : Cell → ℝ) (x : Cell) (u : TransverseCell) :
    transverseFastDensityCorrection β f (transverseFastPoint x u) =
      axialDensityCorrection (fun y => β (transverseFastPoint y u)) f x := by
  simp only [transverseFastDensityCorrection, axialDensityCorrection,
    realCoordinateDeriv_transverseFastSlice]
  rfl

theorem transverseFastDensityCorrection_winding (β : TransverseFastCell → ℝ)
    (f : Cell → ℝ) (N : ℕ) :
    (fun x : Cell => transverseFastDensityCorrection β f (transverseFastPoint x (N • transversePoint x))) =
      axialDensityCorrection (fun x : Cell => β (transverseFastPoint x (N • transversePoint x))) f := by
  funext x
  simp only [transverseFastDensityCorrection, axialDensityCorrection,
    realCoordinateDeriv_transverseFastWinding]
  rfl

private theorem smooth_slowPullback (g : Cell → ℝ)
    (hg : SmoothPeriodicScalar (fun x => (g x : ℂ))) :
    ContDiff ℝ ∞ (fun x : (Fin 2 ⊕ Fin 3) → ℝ => g (slowCoordinates (transverseFastProjection x))) := by
  have hgR : ContDiff ℝ ∞ (g ∘ torusProjection) := by
    simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
      Complex.reCLM.contDiff.comp hg
  simp_rw [slowCoordinates_projection]
  exact hgR.comp smooth_slowCoordinates

theorem transverseFastDensityCorrection_smooth
    (β : TransverseFastCell → ℝ) (hβ : ContDiff ℝ ∞ (β ∘ transverseFastProjection))
    (f : Cell → ℝ) (hf : SmoothPeriodicScalar (fun x => (f x : ℂ))) (hpos : ∀ x, 0 < f x) :
    ContDiff ℝ ∞ (transverseFastDensityCorrection β f ∘ transverseFastProjection) := by
  have h₁ : SmoothPeriodicScalar (fun x => (realCoordinateDeriv 0 f x : ℂ)) :=
    coordinateDeriv_ofReal f hf 0 ▸ hf.coordinateDerivative 0
  have h₂ : SmoothPeriodicScalar (fun x => (realCoordinateDeriv 0 (realCoordinateDeriv 0 f) x : ℂ)) :=
    coordinateDeriv_ofReal (realCoordinateDeriv 0 f) h₁ 0 ▸ h₁.coordinateDerivative 0
  exact ((transverseFastAxialDerivative_smooth hβ).mul (smooth_slowPullback _ h₁) |>.add
    (hβ.mul (smooth_slowPullback _ h₂))).div (smooth_slowPullback _ hf) (fun _ => (hpos _).ne')

private theorem continuous_transverseFastPoint_fast (x : Cell) : Continuous (transverseFastPoint x) := by
  apply continuous_pi
  intro i
  cases i with
  | inl j => exact continuous_apply j
  | inr j => exact continuous_const

private theorem transverseFastAxialDerivative_fastMeanZero
    (β : TransverseFastCell → ℝ) (hβ : ContDiff ℝ ∞ (β ∘ transverseFastProjection))
    (hMean : ∀ x : Cell, (∫ u : TransverseCell, β (transverseFastPoint x u)) = 0) (x : Cell) :
    (∫ u : TransverseCell, transverseFastAxialDerivative β (transverseFastPoint x u)) = 0 := by
  let F (t : ℝ) (u : TransverseCell) := β (transverseFastPoint (x + coordinateShift 0 t) u)
  let D (t : ℝ) (u : TransverseCell) :=
    transverseFastAxialDerivative β (transverseFastPoint (x + coordinateShift 0 t) u)
  have hC := transverseFastProjection_quotient.continuous_iff.mpr hβ.continuous
  have hD := transverseFastProjection_quotient.continuous_iff.mpr
    (transverseFastAxialDerivative_smooth hβ).continuous
  have hF (t : ℝ) : Continuous (F t) := hC.comp (continuous_transverseFastPoint_fast _)
  have hDt (t : ℝ) : Continuous (D t) := hD.comp (continuous_transverseFastPoint_fast _)
  have hdf (u : TransverseCell) (t : ℝ) : HasDerivAt (fun t => F t u) (D t u) t := by
    let g (y : Cell) := β (transverseFastPoint y u)
    have hg := transverseFastSlice_smooth hβ u
    have h := hg.hasDerivAt_translate x 0 t
    rw [coordinateDeriv_ofReal g hg 0, realCoordinateDeriv_transverseFastSlice] at h
    simpa only [F, D, Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
  obtain ⟨B, _, hB, _⟩ := exists_transverseFastAxialDerivativesBounded hβ 1
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure TransverseCell)) (F := F) (F' := D)
    (x₀ := (0:ℝ)) (s := univ) univ_mem (Eventually.of_forall fun t => (hF t).aestronglyMeasurable)
    ((hF 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hDt 0).aestronglyMeasurable)
    (Eventually.of_forall fun u t _ => by
      have hb := hB 1 le_rfl (transverseFastPoint (x + coordinateShift 0 t) u)
      simpa only [D, Real.norm_eq_abs, Function.iterate_one] using hb)
    (integrable_const B) (Eventually.of_forall fun u t _ => hdf u t)).2
  have hzero : (fun t : ℝ => ∫ u : TransverseCell, F t u) = 0 := funext fun t => hMean _
  rw [hzero] at h
  have he := h.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  simpa only [D, coordinateShift_zero, add_zero] using he

theorem transverseFastDensityCorrection_fastMeanZero
    (β : TransverseFastCell → ℝ) (hβ : ContDiff ℝ ∞ (β ∘ transverseFastProjection))
    (hMean : ∀ x : Cell, (∫ u : TransverseCell, β (transverseFastPoint x u)) = 0)
    (f : Cell → ℝ) (x : Cell) :
    (∫ u : TransverseCell, transverseFastDensityCorrection β f (transverseFastPoint x u)) = 0 := by
  have hC := transverseFastProjection_quotient.continuous_iff.mpr hβ.continuous
  have hD := transverseFastProjection_quotient.continuous_iff.mpr
    (transverseFastAxialDerivative_smooth hβ).continuous
  have hIntC : Integrable (fun u : TransverseCell => β (transverseFastPoint x u) *
      realCoordinateDeriv 0 (realCoordinateDeriv 0 f) x) volume :=
    ((hC.comp (continuous_transverseFastPoint_fast x)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).mul_const _
  have hIntD : Integrable (fun u : TransverseCell =>
      transverseFastAxialDerivative β (transverseFastPoint x u) * realCoordinateDeriv 0 f x) volume :=
    ((hD.comp (continuous_transverseFastPoint_fast x)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).mul_const _
  have hDMean := transverseFastAxialDerivative_fastMeanZero β hβ hMean x
  simp only [transverseFastDensityCorrection, show ∀ u, slowCoordinates (transverseFastPoint x u) = x
    from fun _ => rfl]
  rw [integral_div, integral_add hIntD hIntC, integral_mul_const, integral_mul_const,
    hDMean, hMean, zero_mul, zero_mul, add_zero, zero_div]

/-- The two smooth zero-fast-mean profiles produce the exact normalized
axial difference and its product-rule potential after winding. -/
theorem fixedAxialOptical_normalized_transverseFastProfiles
    (a₀ : ℝ → ℝ) (ha₀ : ContDiff ℝ ∞ a₀) (hper : Function.Periodic a₀ 1)
    (hpos : ∀ t, 0 < a₀ t)
    (β : TransverseFastCell → ℝ) (hβ : ContDiff ℝ ∞ (β ∘ transverseFastProjection))
    (hMean : ∀ x : Cell, (∫ u : TransverseCell, β (transverseFastPoint x u)) = 0) :
    let Ch := fixedAxialOpticalDisplacement a₀ ha₀ hper hpos
    let J := axialProfile (opticalJacobian a₀ (fun _ => 1))
    let f := axialOpticalHalfDensity Ch.ψ J
    let d := opticalTransverseFastProfile Ch.ψ J β
    let U := transverseFastDensityCorrection d f
    ContDiff ℝ ∞ (d ∘ transverseFastProjection) ∧
      ContDiff ℝ ∞ (U ∘ transverseFastProjection) ∧
      (∀ x : Cell, (∫ u : TransverseCell, d (transverseFastPoint x u)) = 0) ∧
      (∀ x : Cell, (∫ u : TransverseCell, U (transverseFastPoint x u)) = 0) ∧
      ∀ N : ℕ,
        let dN := axialOpticalTransportedProfile Ch.ψ J
          (fun y => β (transverseFastPoint y (N • transversePoint y)))
        (fun x : Cell => d (transverseFastPoint x (N • transversePoint x))) = dN ∧
          (fun x : Cell => U (transverseFastPoint x (N • transversePoint x))) = axialDensityCorrection dN f := by
  dsimp only
  let Ch := fixedAxialOpticalDisplacement a₀ ha₀ hper hpos
  let j := opticalJacobian a₀ (fun _ => 1)
  let J := axialProfile j
  let f := axialOpticalHalfDensity Ch.ψ J
  let d := opticalTransverseFastProfile Ch.ψ J β
  have hjper := opticalJacobian_periodic a₀ (fun _ => 1) hper (fun _ => rfl)
  have hjs := opticalJacobian_smooth a₀ (fun _ => 1) ha₀ contDiff_const hpos (fun _ => zero_lt_one)
  have hjpos := opticalJacobian_pos a₀ (fun _ => 1) ha₀.continuous continuous_const hpos (fun _ => zero_lt_one)
  have hJs := axialProfile_smooth j hjper hjs
  have hJpos := axialProfile_positive j hjpos
  have hfs := axialOpticalHalfDensity_smooth Ch.ψ Ch.smooth_inverse J hJs hJpos
  have hfpos := axialOpticalHalfDensity_pos Ch.ψ J hJpos
  have hds := opticalTransverseFastProfile_smooth Ch.ψ Ch.smooth_inverse J hJs β hβ
  have hdm := opticalTransverseFastProfile_fastMeanZero Ch.ψ J β hMean
  refine ⟨hds, transverseFastDensityCorrection_smooth d hds f hfs hfpos, hdm,
    transverseFastDensityCorrection_fastMeanZero d hds hdm f, ?_⟩
  intro N
  have hEq := opticalTransverseFastProfile_winding Ch β N
  exact ⟨hEq, (transverseFastDensityCorrection_winding d f N).trans
    (congrArg (fun g => axialDensityCorrection g f) hEq)⟩

end PeriodicAcoustic.Class43

