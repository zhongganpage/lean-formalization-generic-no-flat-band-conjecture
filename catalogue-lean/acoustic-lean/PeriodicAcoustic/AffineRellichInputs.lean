import PeriodicAcoustic.CompactWindowStability
import PeriodicAcoustic.FibreResolventField
import PeriodicAcoustic.ComplexExteriorBounds
import PeriodicAcoustic.ComplexAnalyticSchur

/-! Analytic compact resolvents and uniform speed of weak Rayleigh quotients
along affine coefficient paths with a fixed real Bloch phase. -/

noncomputable section

open MeasureTheory UnitAddTorus Set
open scoped InnerProductSpace BigOperators

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

theorem analyticAt_affineField_pencil (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (E : ℝ) (k : Phase) (s : ℝ) :
    AnalyticAt ℝ (fun t => formPencil (affineField A B t) (affineField_bounded A B hA hB t) E k) s := by
  unfold formPencil
  apply AnalyticAt.sub _ analyticAt_const
  apply Finset.analyticAt_fun_sum
  intro i _
  apply Finset.analyticAt_fun_sum
  intro j _
  simp only [fieldEntryCLM_affine A B hA hB]
  apply Schur.analyticAt_comp analyticAt_const
  apply Schur.analyticAt_comp _ analyticAt_const
  exact analyticAt_const.add ((Complex.ofRealCLM.analyticAt s).smul analyticAt_const)

/-- This total function agrees with the actual compact fibre resolvent at every
admissible parameter. Its definition permits analytic neighborhoods to be taken in ℝ. -/
def affineResolventExtension (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (k : Phase) (s : ℝ) : CellL2 →L[ℂ] CellL2 :=
  (formGraphValue 0).comp ((Ring.inverse
    (formPencil (affineField A B s) (affineField_bounded A B hA hB s) (-1) k)).comp
      (formGraphValue 0).adjoint)

theorem affineResolventExtension_eq (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (k : Phase) (s : ℝ) {a : ℝ} (ha : 0 < a) (hell : RealElliptic (affineField A B s) a) :
    affineResolventExtension A B hA hB k s =
      fibreResolvent (affineField A B s) (affineField_bounded A B hA hB s) a ha hell k := by
  unfold affineResolventExtension fibreResolvent
  rw [referenceFibreInverse_eq_ringInverse]

theorem analyticAt_affineResolventExtension (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (k : Phase) (s : ℝ) {a : ℝ} (ha : 0 < a) (hell : RealElliptic (affineField A B s) a) :
    AnalyticAt ℝ (affineResolventExtension A B hA hB k) s := by
  have hu : IsUnit (formPencil (affineField A B s) (affineField_bounded A B hA hB s) (-1) k) := by
    apply (isUnit_formPencil_iff_omitted _ _ a ha hell _ _).mpr
    intro h
    exact (by norm_num : ¬ 0 ≤ (-1 : ℝ)) (present_nonneg ha.le (affineField_bounded _ _ hA hB s) hell h)
  let T (t : ℝ) := formPencil (affineField A B t) (affineField_bounded A B hA hB t) (-1) k
  have hT : AnalyticAt ℝ (fun t => Ring.inverse (T t)) s :=
    ((analyticOnNhd_inverse (𝕜 := ℝ) (A := formGraph 0 →L[ℂ] formGraph 0)) _ hu).comp
      (f := T) (analyticAt_affineField_pencil A B hA hB (-1) k s)
  exact Schur.analyticAt_comp analyticAt_const (Schur.analyticAt_comp hT analyticAt_const)

/-- Complexify only the affine material parameter; the physical Bloch phase stays real. -/
def complexAffineGraphPencil (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (E : ℝ) (k : Phase) (z : ℂ) : formGraph 0 →L[ℂ] formGraph 0 :=
  (∑ i, ∑ j, (shiftedFormGrad k i).adjoint.comp
    ((fieldEntryCLM A hA i j + z • fieldEntryCLM B hB i j).comp (shiftedFormGrad k j))) -
    (E : ℂ) • (formGraphValue 0).adjoint.comp (formGraphValue 0)

@[simp] theorem complexAffineGraphPencil_real (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (E : ℝ) (k : Phase) (s : ℝ) : complexAffineGraphPencil A B hA hB E k (s : ℂ) =
    formPencil (affineField A B s) (affineField_bounded A B hA hB s) E k := by
  simp only [complexAffineGraphPencil, formPencil, fieldEntryCLM_affine A B hA hB]

theorem analyticAt_complexAffineGraphPencil (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (E : ℝ) (k : Phase) (z : ℂ) : AnalyticAt ℂ (complexAffineGraphPencil A B hA hB E k) z := by
  unfold complexAffineGraphPencil
  apply AnalyticAt.sub _ analyticAt_const
  apply Finset.analyticAt_fun_sum
  intro i _
  apply Finset.analyticAt_fun_sum
  intro j _
  exact Schur.analyticAt_comp_complex analyticAt_const
    (Schur.analyticAt_comp_complex (analyticAt_const.add (analyticAt_id.smul analyticAt_const)) analyticAt_const)

/-- Holomorphic compact-resolvent germ at every elliptic real material parameter.
Its real values agree with the physical resolvent wherever the real tensor is elliptic. -/
def complexAffineResolvent (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (k : Phase) (z : ℂ) : CellL2 →L[ℂ] CellL2 :=
  (formGraphValue 0).comp ((Ring.inverse (complexAffineGraphPencil A B hA hB (-1) k z)).comp
    (formGraphValue 0).adjoint)

theorem complexAffineResolvent_real (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (k : Phase) (s : ℝ) {a : ℝ} (ha : 0 < a) (hell : RealElliptic (affineField A B s) a) :
    complexAffineResolvent A B hA hB k (s : ℂ) =
      fibreResolvent (affineField A B s) (affineField_bounded A B hA hB s) a ha hell k := by
  rw [← affineResolventExtension_eq A B hA hB k s ha hell]
  simp only [complexAffineResolvent, complexAffineGraphPencil_real, affineResolventExtension]

theorem analyticAt_complexAffineResolvent (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (k : Phase) (s : ℝ) {a : ℝ} (ha : 0 < a) (hell : RealElliptic (affineField A B s) a) :
    AnalyticAt ℂ (complexAffineResolvent A B hA hB k) (s : ℂ) := by
  let T := complexAffineGraphPencil A B hA hB (-1) k
  have hu : IsUnit (T (s : ℂ)) := by
    change IsUnit (complexAffineGraphPencil A B hA hB (-1) k (s : ℂ))
    rw [complexAffineGraphPencil_real]
    apply (isUnit_formPencil_iff_omitted _ _ a ha hell _ _).mpr
    intro h
    exact (by norm_num : ¬ 0 ≤ (-1 : ℝ)) (present_nonneg ha.le (affineField_bounded _ _ hA hB s) hell h)
  have hT : AnalyticAt ℂ (fun z => Ring.inverse (T z)) (s : ℂ) :=
    ((analyticOnNhd_inverse (𝕜 := ℂ) (A := formGraph 0 →L[ℂ] formGraph 0)) _ hu).comp
      (f := T) (analyticAt_complexAffineGraphPencil A B hA hB (-1) k (s : ℂ))
  exact Schur.analyticAt_comp_complex analyticAt_const (Schur.analyticAt_comp_complex hT analyticAt_const)

/-- The weak energy of every fixed vector varies affinely, including at crossings. -/
theorem affineField_weakForm (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    {k : Phase} (u v : FormVector k) (t : ℝ) :
    weakForm (affineField A B t) u v = weakForm A u v + (t : ℂ) * weakForm B u v := by
  rw [weakForm_eq_fieldEntryCLM _ (affineField_bounded A B hA hB t), weakForm_eq_fieldEntryCLM _ hA,
    weakForm_eq_fieldEntryCLM _ hB]
  simp only [fieldEntryCLM_affine A B hA hB, add_apply, smul_apply, inner_add_right, inner_smul_right,
    Finset.sum_add_distrib, Finset.mul_sum]

/-- A tensor's entry multiplier norms bound its weak kinetic energy at every real phase. -/
theorem weakForm_norm_le_tensorNormSum (B : Field) (hB : BoundedField B) {k : Phase} (u : FormVector k) :
    ‖weakForm B u u‖ ≤ tensorNormSum B hB * (∑ j, ‖u.grad j‖ ^ 2) := by
  let K := ∑ j, ‖u.grad j‖ ^ 2
  have hv (i : Fin 3) : ‖u.grad i‖ ^ 2 ≤ K :=
    Finset.single_le_sum (fun j _ => sq_nonneg ‖u.grad j‖) (Finset.mem_univ i)
  have hu (i j : Fin 3) : ‖u.grad i‖ * ‖u.grad j‖ ≤ K := by
    nlinarith only [hv i, hv j, sq_nonneg (‖u.grad i‖ - ‖u.grad j‖)]
  rw [weakForm_eq_fieldEntryCLM B hB, tensorNormSum, Finset.sum_mul]
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_mul]
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro j _
  let M := fieldEntryCLM B hB i j
  calc ‖inner ℂ (u.grad i) (M (u.grad j))‖ ≤ ‖u.grad i‖ * ‖M (u.grad j)‖ := norm_inner_le_norm _ _
    _ ≤ ‖u.grad i‖ * (‖M‖ * ‖u.grad j‖) := mul_le_mul_of_nonneg_left (M.le_opNorm _) (norm_nonneg _)
    _ = ‖M‖ * (‖u.grad i‖ * ‖u.grad j‖) := by ring
    _ ≤ ‖M‖ * K := mul_le_mul_of_nonneg_left (hu i j) (norm_nonneg _)

/-- The relative speed constant ‖B‖₍sum₎/a is uniform in the mode, phase and energy.
Dividing by a fixed vector's squared L² mass gives the same Rayleigh quotient estimate. -/
theorem affineField_relative_energy_speed (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    {s t a : ℝ} (ha : 0 < a) (hell : RealElliptic (affineField A B s) a)
    {k : Phase} (u : FormVector k) :
    |(weakForm (affineField A B t) u u).re - (weakForm (affineField A B s) u u).re| ≤
      |t-s| * (tensorNormSum B hB / a) * (weakForm (affineField A B s) u u).re := by
  let Q := (weakForm (affineField A B s) u u).re
  have hk := weakForm_floor (affineField_bounded A B hA hB s) hell u
  rw [kinetic, (gradient_parseval k u.val u.grad u.grad_coeff).tsum_eq] at hk
  simp_rw [← mass_fourierCoeff, mass_eq_norm] at hk
  have hK : (∑ j, ‖u.grad j‖ ^ 2) ≤ Q / a := (le_div_iff₀ ha).mpr (by simpa [Q, mul_comm] using hk)
  have hN : 0 ≤ tensorNormSum B hB := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
  have hD : |(weakForm B u u).re| ≤ (tensorNormSum B hB / a) * Q := calc
    _ ≤ ‖weakForm B u u‖ := Complex.abs_re_le_norm _
    _ ≤ _ := weakForm_norm_le_tensorNormSum B hB u
    _ ≤ tensorNormSum B hB * (Q/a) := mul_le_mul_of_nonneg_left hK hN
    _ = _ := by ring
  have hid : (weakForm (affineField A B t) u u).re - (weakForm (affineField A B s) u u).re =
      (t-s) * (weakForm B u u).re := by
    simp only [affineField_weakForm _ _ hA hB, Complex.add_re, Complex.re_ofReal_mul]
    ring
  rw [hid, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hD (abs_nonneg _)

end PeriodicAcoustic
