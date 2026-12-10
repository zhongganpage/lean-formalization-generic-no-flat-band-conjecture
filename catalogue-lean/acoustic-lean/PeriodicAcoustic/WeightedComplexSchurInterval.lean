import PeriodicAcoustic.ComplexSchurInterval
import PeriodicAcoustic.WeightedComplexSchurResidual

/-! A frozen exterior chart at the upper energy endpoint gives a unit
inverse bound at every energy in the interval. The trial maps and the
weighted endpoint norms are evaluated in that same chart. -/

noncomputable section

open Set UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.ComplexResidual

attribute [local instance] circleHaarMeasureSpace

section OperatorNorm

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

private theorem affine_opNorm_le_endpoints (f : ℝ → X →L[ℂ] Y)
    (haffine : ∀ E, f E = f 0 + (E : ℂ) • (f 1 - f 0)) {l h E : ℝ} (hE : E ∈ Icc l h) :
    ‖f E‖ ≤ max ‖f l‖ ‖f h‖ := by
  obtain ⟨a, b, ha, hb, hab, hval⟩ := Icc_subset_segment hE
  have hab' : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
  have hval' : (a : ℂ) * (l : ℂ) + (b : ℂ) * (h : ℂ) = (E : ℂ) := by
    exact_mod_cast (show a * l + b * h = E from hval)
  have hmix : (a : ℂ) • f l + (b : ℂ) • f h = f E := by
    calc
      _ = ((a : ℂ) + (b : ℂ)) • f 0 +
          ((a : ℂ) * (l : ℂ) + (b : ℂ) * (h : ℂ)) • (f 1 - f 0) := by
        rw [haffine l, haffine h]
        simp only [smul_add, smul_smul, add_smul]
        abel
      _ = f E := by rw [hab', hval', one_smul, ← haffine E]
  rw [← hmix]
  calc
    _ ≤ a * ‖f l‖ + b * ‖f h‖ := by
      simpa only [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] using
        norm_add_le ((a : ℂ) • f l) ((b : ℂ) • f h)
    _ ≤ a * max ‖f l‖ ‖f h‖ + b * max ‖f l‖ ‖f h‖ :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
    _ = _ := by rw [← add_mul, hab, one_mul]

theorem lower_bound_of_operator_error (F G : X →L[ℂ] Y) {m c : ℝ}
    (hF : ∀ v, m * ‖v‖ ≤ ‖F v‖) (herr : ‖G - F‖ ≤ c) (v : X) :
    (m - c) * ‖v‖ ≤ ‖G v‖ := by
  have hl := norm_sub_norm_le (F v) (G v)
  rw [norm_sub_rev (F v) (G v)] at hl
  have hdiff : ‖G v - F v‖ ≤ c * ‖v‖ :=
    ((G - F).le_opNorm v).trans (mul_le_mul_of_nonneg_right herr (norm_nonneg _))
  rw [sub_mul]
  linarith [hF v]

private theorem weighted_interval_opNorm_nonneg (F : X →L[ℂ] Y) : 0 ≤ ‖F‖ := norm_nonneg _

end OperatorNorm

private abbrev lowSpaceNorm (S : Finset Index) : NormedSpace ℂ (lowGraph 0 S) :=
  (Submodule.innerProductSpace (lowGraph 0 S)).toNormedSpace

private abbrev exteriorSpaceNorm (S : Finset Index) : NormedSpace ℂ (exteriorGraph 0 S) :=
  (Submodule.innerProductSpace (exteriorGraph 0 S)).toNormedSpace

variable (W : ComparableFourierWeight) (A : Field) (hA : BoundedField A)
  (z : Fin 3 → ℂ) (S : Finset Index)

private abbrev chartAdjoint : exteriorGraph 0 S →L[ℂ] exteriorGraph 0 S :=
  ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := exteriorGraph 0 S) (F := exteriorGraph 0 S)
    (W.exteriorChart S).toContinuousLinearMap

/-- Left residual as a function of energy in the fixed weighted chart. -/
def weightedLeftResidualAt (XL : exteriorGraph 0 S →L[ℂ] lowGraph 0 S) (E : ℝ) :
    exteriorGraph 0 S →L[ℂ] lowGraph 0 S :=
  weightedUpperBlock W A hA E z S - XL.comp (weightedExteriorCompression W A hA E z S)

/-- Right residual as a function of energy in the fixed weighted chart. -/
def weightedRightResidualAt (XR : lowGraph 0 S →L[ℂ] exteriorGraph 0 S) (E : ℝ) :
    lowGraph 0 S →L[ℂ] exteriorGraph 0 S :=
  weightedLowerBlock W A hA E z S - (weightedExteriorCompression W A hA E z S).comp XR

/-- Trial Schur operator computed with fixed weighted exterior coordinates. -/
def weightedTrialEffectiveAt (XR : lowGraph 0 S →L[ℂ] exteriorGraph 0 S)
    (XL : exteriorGraph 0 S →L[ℂ] lowGraph 0 S) (E : ℝ) : lowGraph 0 S →L[ℂ] lowGraph 0 S :=
  lowBlock A hA E z S - (weightedUpperBlock W A hA E z S).comp XR -
    XL.comp (weightedLowerBlock W A hA E z S) +
      XL.comp ((weightedExteriorCompression W A hA E z S).comp XR)

private theorem weightedLeftResidualAt_eq (XL : exteriorGraph 0 S →L[ℂ] lowGraph 0 S) (E : ℝ) :
    weightedLeftResidualAt W A hA z S XL E =
      (leftResidualAt A hA z S (XL.comp (chartAdjoint W S)) E).comp (W.exteriorChart S).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [weightedLeftResidualAt, weightedUpperBlock, weightedExteriorCompression, leftResidualAt,
    ContinuousLinearMap.comp_apply, sub_apply]

private theorem weightedRightResidualAt_eq (XR : lowGraph 0 S →L[ℂ] exteriorGraph 0 S) (E : ℝ) :
    weightedRightResidualAt W A hA z S XR E =
      (chartAdjoint W S).comp (rightResidualAt A hA z S ((W.exteriorChart S).toContinuousLinearMap.comp XR) E) := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [weightedRightResidualAt, weightedLowerBlock, weightedExteriorCompression, rightResidualAt,
    ContinuousLinearMap.comp_apply, sub_apply, map_sub]

private theorem weightedTrialEffectiveAt_eq (XR : lowGraph 0 S →L[ℂ] exteriorGraph 0 S)
    (XL : exteriorGraph 0 S →L[ℂ] lowGraph 0 S) (E : ℝ) :
    weightedTrialEffectiveAt W A hA z S XR XL E =
      trialEffectiveAt A hA z S ((W.exteriorChart S).toContinuousLinearMap.comp XR) (XL.comp (chartAdjoint W S)) E := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [weightedTrialEffectiveAt, weightedUpperBlock, weightedLowerBlock, weightedExteriorCompression,
    trialEffectiveAt, ContinuousLinearMap.comp_apply, sub_apply, add_apply]

private theorem weightedLeftResidualAt_affine (XL : exteriorGraph 0 S →L[ℂ] lowGraph 0 S) (E : ℝ) :
    weightedLeftResidualAt W A hA z S XL E = weightedLeftResidualAt W A hA z S XL 0 + (E : ℂ) •
      (weightedLeftResidualAt W A hA z S XL 1 - weightedLeftResidualAt W A hA z S XL 0) := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [weightedLeftResidualAt_eq, leftResidualAt_affine A hA z S _ E,
    ContinuousLinearMap.comp_apply, sub_apply, add_apply, smul_apply]

private theorem weightedRightResidualAt_affine (XR : lowGraph 0 S →L[ℂ] exteriorGraph 0 S) (E : ℝ) :
    weightedRightResidualAt W A hA z S XR E = weightedRightResidualAt W A hA z S XR 0 + (E : ℂ) •
      (weightedRightResidualAt W A hA z S XR 1 - weightedRightResidualAt W A hA z S XR 0) := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [weightedRightResidualAt_eq, rightResidualAt_affine A hA z S _ E,
    ContinuousLinearMap.comp_apply, sub_apply, add_apply, smul_apply, map_sub, map_add, map_smul]

theorem weightedLeftResidualAt_norm_le_endpoints (XL : exteriorGraph 0 S →L[ℂ] lowGraph 0 S)
    {l h E : ℝ} (hE : E ∈ Icc l h) :
    ‖weightedLeftResidualAt W A hA z S XL E‖ ≤
      max ‖weightedLeftResidualAt W A hA z S XL l‖ ‖weightedLeftResidualAt W A hA z S XL h‖ :=
  @affine_opNorm_le_endpoints _ _ _ (exteriorSpaceNorm S) _ (lowSpaceNorm S)
    (weightedLeftResidualAt W A hA z S XL) (weightedLeftResidualAt_affine W A hA z S XL) l h E hE

theorem weightedRightResidualAt_norm_le_endpoints (XR : lowGraph 0 S →L[ℂ] exteriorGraph 0 S)
    {l h E : ℝ} (hE : E ∈ Icc l h) :
    ‖weightedRightResidualAt W A hA z S XR E‖ ≤
      max ‖weightedRightResidualAt W A hA z S XR l‖ ‖weightedRightResidualAt W A hA z S XR h‖ :=
  @affine_opNorm_le_endpoints _ _ _ (lowSpaceNorm S) _ (exteriorSpaceNorm S)
    (weightedRightResidualAt W A hA z S XR) (weightedRightResidualAt_affine W A hA z S XR) l h E hE

theorem weightedTrialEffectiveAt_midpoint_error (XR : lowGraph 0 S →L[ℂ] exteriorGraph 0 S)
    (XL : exteriorGraph 0 S →L[ℂ] lowGraph 0 S) {l h E : ℝ} (hE : E ∈ Icc l h) :
    ‖weightedTrialEffectiveAt W A hA z S XR XL E -
        weightedTrialEffectiveAt W A hA z S XR XL ((l + h) / 2)‖ ≤
      ((h - l) / 2) * ‖weightedTrialEffectiveAt W A hA z S XR XL 1 -
        weightedTrialEffectiveAt W A hA z S XR XL 0‖ := by
  simpa only [weightedTrialEffectiveAt_eq] using
    trialEffectiveAt_midpoint_error A hA z S ((W.exteriorChart S).toContinuousLinearMap.comp XR)
      (XL.comp (chartAdjoint W S)) hE

set_option maxHeartbeats 1400000 in
/-- A single weighted certificate excludes the whole closed interval. The
sharp weights use the upper endpoint and are held fixed across the interval. -/
theorem noFlatOn_of_sharpWeightedResidual_endpoints (hs : ∀ x i j, A x i j = A x j i)
    {a B l h m : ℝ} (ha : 0 < a) (hell : RealElliptic A a) (k b : Phase)
    (hB : ∀ x, imaginaryPhaseQuadratic A b x ≤ B)
    (hW : ∀ n ∉ S, W.weight n = sharpExteriorFourierWeight a k B h n)
    (XR : lowGraph 0 S →L[ℂ] exteriorGraph 0 S) (XL : exteriorGraph 0 S →L[ℂ] lowGraph 0 S)
    (hmid : ∀ v, m * ‖v‖ ≤ ‖weightedTrialEffectiveAt W A hA (phaseWithImaginaryPart k b) S XR XL ((l + h) / 2) v‖)
    (hmargin :
      max ‖weightedLeftResidualAt W A hA (phaseWithImaginaryPart k b) S XL l‖
          ‖weightedLeftResidualAt W A hA (phaseWithImaginaryPart k b) S XL h‖ *
        max ‖weightedRightResidualAt W A hA (phaseWithImaginaryPart k b) S XR l‖
          ‖weightedRightResidualAt W A hA (phaseWithImaginaryPart k b) S XR h‖ <
      m - ((h - l) / 2) * ‖weightedTrialEffectiveAt W A hA (phaseWithImaginaryPart k b) S XR XL 1 -
        weightedTrialEffectiveAt W A hA (phaseWithImaginaryPart k b) S XR XL 0‖) :
    NoFlatOn A (Icc l h) := by
  apply (noFlatOn_iff_not_flat A (Icc l h)).mpr
  intro E hE
  let zp := phaseWithImaginaryPart k b
  let Γ := weightedTrialEffectiveAt W A hA zp S XR XL
  let L := weightedLeftResidualAt W A hA zp S XL
  let R := weightedRightResidualAt W A hA zp S XR
  let err := ((h - l) / 2) * ‖Γ 1 - Γ 0‖
  apply not_flat_of_sharpWeightedResidual W A hA E S hs ha hell k b hB hE.2 hW XR XL (m := m - err)
  change (∀ v, (m - err) * ‖v‖ ≤ ‖Γ E v‖) ∧ ‖L E‖ * ‖R E‖ < m - err
  constructor
  · exact @lower_bound_of_operator_error _ _ _ (lowSpaceNorm S) _ (lowSpaceNorm S)
      (Γ ((l + h) / 2)) (Γ E) m err hmid (weightedTrialEffectiveAt_midpoint_error W A hA zp S XR XL hE)
  · have hl := weightedLeftResidualAt_norm_le_endpoints W A hA zp S XL hE
    have hr := weightedRightResidualAt_norm_le_endpoints W A hA zp S XR hE
    have hl₀ := @weighted_interval_opNorm_nonneg _ _ _ (exteriorSpaceNorm S) _ (lowSpaceNorm S) (L l)
    have hr₀ := @weighted_interval_opNorm_nonneg _ _ _ (lowSpaceNorm S) _ (exteriorSpaceNorm S) (R E)
    exact (mul_le_mul hl hr hr₀ (hl₀.trans (le_max_left _ _))).trans_lt hmargin

end PeriodicAcoustic.ComplexResidual
