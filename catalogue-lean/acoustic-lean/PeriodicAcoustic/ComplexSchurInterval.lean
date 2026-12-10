import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.Module
import PeriodicAcoustic.ComplexSchurResidual

/-! For a fixed complex phase and fixed trial maps, the Schur residuals are
affine in energy. This turns endpoint norms and a midpoint margin into a
uniform certificate in the fixed graph norms. -/

noncomputable section

open Set UnitAddTorus

namespace PeriodicAcoustic.ComplexResidual

attribute [local instance] circleHaarMeasureSpace

theorem norm_at_energy_le_endpoints {V : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℂ V] (f : ℝ → V) (M : V) (haffine : ∀ E, f E = f 0 + (E : ℂ) • M)
    {l h E : ℝ} (hE : E ∈ Icc l h) : ‖f E‖ ≤ max ‖f l‖ ‖f h‖ := by
  obtain ⟨a, b, ha, hb, hab, hval⟩ := Icc_subset_segment hE
  have hab' : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
  have hval' : (a : ℂ) * (l : ℂ) + (b : ℂ) * (h : ℂ) = (E : ℂ) := by
    exact_mod_cast (show a * l + b * h = E from hval)
  have hmix : (a : ℂ) • f l + (b : ℂ) • f h = f E := by
    calc
      _ = ((a : ℂ) + (b : ℂ)) • f 0 +
          ((a : ℂ) * (l : ℂ) + (b : ℂ) * (h : ℂ)) • M := by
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

theorem norm_at_energy_sub_midpoint {V : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℂ V] (f : ℝ → V) (M : V) (haffine : ∀ E, f E = f 0 + (E : ℂ) • M)
    {l h E : ℝ} (hE : E ∈ Icc l h) :
    ‖f E - f ((l + h) / 2)‖ ≤ ((h - l) / 2) * ‖M‖ := by
  let m := (l + h) / 2
  change ‖f E - f m‖ ≤ _
  have hdiff : f E - f m = ((E - m : ℝ) : ℂ) • M := by
    rw [haffine E, haffine m, Complex.ofReal_sub, sub_smul]
    abel
  rw [hdiff, norm_smul, Complex.norm_real]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg M)
  apply abs_le.mpr
  dsimp [m]
  constructor <;> linarith [hE.1, hE.2]

section OperatorNorm

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

private theorem opNorm_at_energy_le_endpoints (f : ℝ → X →L[ℂ] Y) (M : X →L[ℂ] Y)
    (haffine : ∀ E, f E = f 0 + (E : ℂ) • M) {l h E : ℝ} (hE : E ∈ Icc l h) :
    ‖f E‖ ≤ max ‖f l‖ ‖f h‖ :=
  norm_at_energy_le_endpoints f M haffine hE

private theorem opNorm_at_energy_sub_midpoint (f : ℝ → X →L[ℂ] Y) (M : X →L[ℂ] Y)
    (haffine : ∀ E, f E = f 0 + (E : ℂ) • M) {l h E : ℝ} (hE : E ∈ Icc l h) :
    ‖f E - f ((l + h) / 2)‖ ≤ ((h - l) / 2) * ‖M‖ :=
  norm_at_energy_sub_midpoint f M haffine hE

private theorem apply_norm_difference_le (F G : X →L[ℂ] Y) (v : X) :
    ‖F v - G v‖ ≤ ‖F - G‖ * ‖v‖ :=
  (F - G).le_opNorm v

private theorem operator_norm_nonnegative (F : X →L[ℂ] Y) : 0 ≤ ‖F‖ := norm_nonneg _

end OperatorNorm

private abbrev lowNormedSpace (S : Finset Index) : NormedSpace ℂ (lowGraph 0 S) :=
  (Submodule.innerProductSpace (lowGraph 0 S)).toNormedSpace

private abbrev exteriorNormedSpace (S : Finset Index) : NormedSpace ℂ (exteriorGraph 0 S) :=
  (Submodule.innerProductSpace (exteriorGraph 0 S)).toNormedSpace

variable (A : Field) (hA : BoundedField A) (z : Fin 3 → ℂ) (S : Finset Index)

/-- Trial left residual as a function of energy, independent of how the
inverse of the exterior compression is chosen. -/
def leftResidualAt (XL : exteriorGraph 0 S →L[ℂ] lowGraph 0 S) (E : ℝ) :
    exteriorGraph 0 S →L[ℂ] lowGraph 0 S :=
  upperBlock A hA E z S - XL.comp (complexExteriorCompression A hA E z S)

/-- Trial right residual as a function of energy. -/
def rightResidualAt (XR : lowGraph 0 S →L[ℂ] exteriorGraph 0 S) (E : ℝ) :
    lowGraph 0 S →L[ℂ] exteriorGraph 0 S :=
  lowerBlock A hA E z S - (complexExteriorCompression A hA E z S).comp XR

/-- Trial Schur operator as a function of energy. -/
def trialEffectiveAt (XR : lowGraph 0 S →L[ℂ] exteriorGraph 0 S)
    (XL : exteriorGraph 0 S →L[ℂ] lowGraph 0 S) (E : ℝ) : lowGraph 0 S →L[ℂ] lowGraph 0 S :=
  lowBlock A hA E z S - (upperBlock A hA E z S).comp XR -
    XL.comp (lowerBlock A hA E z S) + XL.comp ((complexExteriorCompression A hA E z S).comp XR)

set_option maxHeartbeats 500000 in
theorem complexFormPencil_affine_energy (E : ℝ) :
    complexFormPencil A hA E z = complexFormPencil A hA 0 z + (E : ℂ) •
      (complexFormPencil A hA 1 z - complexFormPencil A hA 0 z) := by
  let M := (formGraphValue 0).adjoint.comp (formGraphValue 0)
  have hmass (r : ℝ) : complexFormPencil A hA r z = complexFormPencil A hA 0 z - (r : ℂ) • M := by
    simp only [M, complexFormPencil, Complex.ofReal_zero, zero_smul, sub_zero]
  rw [hmass E, hmass 1, Complex.ofReal_one, one_smul]
  rw [show complexFormPencil A hA 0 z - M - complexFormPencil A hA 0 z = -M by abel]
  rw [smul_neg]
  exact sub_eq_add_neg _ _

theorem leftResidualAt_affine (XL : exteriorGraph 0 S →L[ℂ] lowGraph 0 S) (E : ℝ) :
    leftResidualAt A hA z S XL E = leftResidualAt A hA z S XL 0 + (E : ℂ) •
      (leftResidualAt A hA z S XL 1 - leftResidualAt A hA z S XL 0) := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [leftResidualAt, upperBlock, complexExteriorCompression,
    complexFormPencil_affine_energy A hA z E, ContinuousLinearMap.comp_apply, sub_apply,
    add_apply, smul_apply, map_add, map_sub, map_smul]
  module

theorem rightResidualAt_affine (XR : lowGraph 0 S →L[ℂ] exteriorGraph 0 S) (E : ℝ) :
    rightResidualAt A hA z S XR E = rightResidualAt A hA z S XR 0 + (E : ℂ) •
      (rightResidualAt A hA z S XR 1 - rightResidualAt A hA z S XR 0) := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [rightResidualAt, lowerBlock, complexExteriorCompression,
    complexFormPencil_affine_energy A hA z E, ContinuousLinearMap.comp_apply, sub_apply,
    add_apply, smul_apply, map_add, map_sub, map_smul]
  module

private theorem trialEffectiveAt_affine (XR : lowGraph 0 S →L[ℂ] exteriorGraph 0 S)
    (XL : exteriorGraph 0 S →L[ℂ] lowGraph 0 S) (E : ℝ) :
    trialEffectiveAt A hA z S XR XL E = trialEffectiveAt A hA z S XR XL 0 + (E : ℂ) •
      (trialEffectiveAt A hA z S XR XL 1 - trialEffectiveAt A hA z S XR XL 0) := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [trialEffectiveAt, lowBlock, upperBlock, lowerBlock, complexExteriorCompression,
    complexFormPencil_affine_energy A hA z E, ContinuousLinearMap.comp_apply, sub_apply,
    add_apply, smul_apply, map_add, map_sub, map_smul]
  module

/-- The left residual is bounded on a closed energy interval by its endpoint values. -/
theorem leftResidualAt_norm_le_endpoints (XL : exteriorGraph 0 S →L[ℂ] lowGraph 0 S)
    {l h E : ℝ} (hE : E ∈ Icc l h) :
    ‖leftResidualAt A hA z S XL E‖ ≤ max ‖leftResidualAt A hA z S XL l‖ ‖leftResidualAt A hA z S XL h‖ :=
  @opNorm_at_energy_le_endpoints _ _ _ (exteriorNormedSpace S) _ (lowNormedSpace S)
    (leftResidualAt A hA z S XL) _ (leftResidualAt_affine A hA z S XL) l h E hE

/-- The right residual is bounded on a closed energy interval by its endpoint values. -/
theorem rightResidualAt_norm_le_endpoints (XR : lowGraph 0 S →L[ℂ] exteriorGraph 0 S)
    {l h E : ℝ} (hE : E ∈ Icc l h) :
    ‖rightResidualAt A hA z S XR E‖ ≤ max ‖rightResidualAt A hA z S XR l‖ ‖rightResidualAt A hA z S XR h‖ :=
  @opNorm_at_energy_le_endpoints _ _ _ (lowNormedSpace S) _ (exteriorNormedSpace S)
    (rightResidualAt A hA z S XR) _ (rightResidualAt_affine A hA z S XR) l h E hE

/-- The norm of the energy slope times the half-width bounds the variation
of the trial Schur operator from the midpoint. -/
theorem trialEffectiveAt_midpoint_error (XR : lowGraph 0 S →L[ℂ] exteriorGraph 0 S)
    (XL : exteriorGraph 0 S →L[ℂ] lowGraph 0 S) {l h E : ℝ} (hE : E ∈ Icc l h) :
    ‖trialEffectiveAt A hA z S XR XL E - trialEffectiveAt A hA z S XR XL ((l + h) / 2)‖ ≤
      ((h - l) / 2) * ‖trialEffectiveAt A hA z S XR XL 1 - trialEffectiveAt A hA z S XR XL 0‖ :=
  @opNorm_at_energy_sub_midpoint _ _ _ (lowNormedSpace S) _ (lowNormedSpace S)
    (trialEffectiveAt A hA z S XR XL) _ (trialEffectiveAt_affine A hA z S XR XL) l h E hE

set_option maxHeartbeats 1600000 in
/-- A single complex phase certifies the whole closed interval from the two
residual endpoint norms, a uniform exterior inverse bound, and the trial
Schur lower bound at the midpoint. -/
theorem noFlatOn_of_interval_endpoints (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (XR : lowGraph 0 S →L[ℂ] exteriorGraph 0 S) (XL : exteriorGraph 0 S →L[ℂ] lowGraph 0 S)
    {l h m K : ℝ}
    (D : ∀ E ∈ Icc l h, exteriorGraph 0 S ≃L[ℂ] exteriorGraph 0 S)
    (hD : ∀ E (hE : E ∈ Icc l h), (D E hE).toContinuousLinearMap = complexExteriorCompression A hA E z S)
    (hK : ∀ E (hE : E ∈ Icc l h), ‖(D E hE).symm.toContinuousLinearMap‖ ≤ K)
    (hmid : ∀ v, m * ‖v‖ ≤ ‖trialEffectiveAt A hA z S XR XL ((l + h) / 2) v‖)
    (hmargin : max ‖leftResidualAt A hA z S XL l‖ ‖leftResidualAt A hA z S XL h‖ * K *
      max ‖rightResidualAt A hA z S XR l‖ ‖rightResidualAt A hA z S XR h‖ <
      m - ((h - l) / 2) * ‖trialEffectiveAt A hA z S XR XL 1 - trialEffectiveAt A hA z S XR XL 0‖) :
    NoFlatOn A (Icc l h) := by
  apply (noFlatOn_iff_not_flat A (Icc l h)).mpr
  intro E hE
  let T := trialEffectiveAt A hA z S XR XL
  let err := ((h - l) / 2) * ‖T 1 - T 0‖
  apply not_flat_of_residual A hA E z S a ha hell (D E hE) (hD E hE) XR XL (m := m - err)
  unfold Passes Schur.trialEffective Schur.leftResidual Schur.rightResidual
  rw [hD E hE]
  change (∀ v, (m - err) * ‖v‖ ≤ ‖T E v‖) ∧
    ‖leftResidualAt A hA z S XL E‖ * ‖(D E hE).symm.toContinuousLinearMap‖ *
      ‖rightResidualAt A hA z S XR E‖ < m - err
  constructor
  · intro v
    have hdiff := @apply_norm_difference_le _ _ _ (lowNormedSpace S) _ (lowNormedSpace S)
      (T E) (T ((l + h) / 2)) v
    have herror := mul_le_mul_of_nonneg_right (trialEffectiveAt_midpoint_error A hA z S XR XL hE)
      (norm_nonneg v)
    have hnorm := (norm_sub_norm_le (T ((l + h) / 2) v) (T E v)).trans
      ((norm_sub_rev _ _).le.trans (hdiff.trans herror))
    change ‖T ((l + h) / 2) v‖ - ‖T E v‖ ≤ err * ‖v‖ at hnorm
    rw [sub_mul]
    linarith [hmid v]
  · have hleft := leftResidualAt_norm_le_endpoints A hA z S XL hE
    have hright := rightResidualAt_norm_le_endpoints A hA z S XR hE
    have hInv := @operator_norm_nonnegative _ _ _ (exteriorNormedSpace S) _ (exteriorNormedSpace S)
      (D E hE).symm.toContinuousLinearMap
    have hLeft := @operator_norm_nonnegative _ _ _ (exteriorNormedSpace S) _ (lowNormedSpace S)
      (leftResidualAt A hA z S XL l)
    have hRight := @operator_norm_nonnegative _ _ _ (lowNormedSpace S) _ (exteriorNormedSpace S)
      (rightResidualAt A hA z S XR E)
    have hL₀ := hLeft.trans (le_max_left _ ‖leftResidualAt A hA z S XL h‖)
    have hprod := mul_le_mul hleft (hK E hE) hInv hL₀
    exact (mul_le_mul hprod hright hRight (mul_nonneg hL₀ (hInv.trans (hK E hE)))).trans_lt hmargin

set_option maxHeartbeats 1600000 in
/-- A uniform coercivity constant supplies the exterior inverse bound in
the closed-interval certificate. -/
theorem noFlatOn_of_coercive_interval_endpoints (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (XR : lowGraph 0 S →L[ℂ] exteriorGraph 0 S) (XL : exteriorGraph 0 S →L[ℂ] lowGraph 0 S)
    {l h m c : ℝ} (hc : 0 < c)
    (hcoer : ∀ E ∈ Icc l h, ComplexCoercive (H := exteriorGraph 0 S)
      (complexExteriorCompression A hA E z S) c)
    (hmid : ∀ v, m * ‖v‖ ≤ ‖trialEffectiveAt A hA z S XR XL ((l + h) / 2) v‖)
    (hmargin : max ‖leftResidualAt A hA z S XL l‖ ‖leftResidualAt A hA z S XL h‖ * c⁻¹ *
      max ‖rightResidualAt A hA z S XR l‖ ‖rightResidualAt A hA z S XR h‖ <
      m - ((h - l) / 2) * ‖trialEffectiveAt A hA z S XR XL 1 - trialEffectiveAt A hA z S XR XL 0‖) :
    NoFlatOn A (Icc l h) :=
  noFlatOn_of_interval_endpoints A hA z S a ha hell XR XL
    (fun E hE => (hcoer E hE).equiv hc) (fun _ _ => rfl)
    (fun E hE => (hcoer E hE).norm_inverse_le hc) hmid hmargin

end PeriodicAcoustic.ComplexResidual
