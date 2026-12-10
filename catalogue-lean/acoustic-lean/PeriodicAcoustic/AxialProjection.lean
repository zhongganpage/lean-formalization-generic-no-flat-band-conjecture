import PeriodicAcoustic.FormHilbert

/-! Fourier projections onto a fixed first-coordinate frequency. A common
projection of the value and all shifted derivatives preserves the form graph. -/

noncomputable section

open UnitAddTorus MeasureTheory
open scoped ComplexConjugate

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

private theorem l2_ext {f g : CellL2} (heq : ∀ n, mFourierCoeff f n = mFourierCoeff g n) :
    f = g := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simpa only [mFourierBasis_repr] using heq n

private def masked (r : ℤ) (f : CellL2) (n : Index) :=
  if n 0 = r then mFourierCoeff f n else 0

private theorem masked_le (r : ℤ) (f : CellL2) (n : Index) :
    ‖masked r f n‖^2 ≤ ‖mFourierCoeff f n‖^2 := by
  by_cases h : n 0 = r <;> simp [masked, h]

private theorem masked_summable (r : ℤ) (f : CellL2) :
    Summable (fun n => ‖masked r f n‖^2) :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (masked_le r f)
    (hasSum_sq_mFourierCoeff f).summable

private def axisLinear (r : ℤ) : CellL2 →ₗ[ℂ] CellL2 where
  toFun f := synthesizeL2 (masked r f) (masked_summable r f)
  map_add' f g := by
    apply l2_ext
    intro n
    rw [fourierCoeff_synthesizeL2, ← coefficientCLM_apply n (_ + _), map_add]
    simp only [coefficientCLM_apply, fourierCoeff_synthesizeL2]
    by_cases h : n 0 = r
    · simp only [masked, h, ite_true]
      simpa only [coefficientCLM_apply] using (coefficientCLM n).map_add f g
    · simp [masked, h]
  map_smul' c f := by
    apply l2_ext
    intro n
    rw [fourierCoeff_synthesizeL2, ← coefficientCLM_apply n (_ • _), map_smul]
    simp only [coefficientCLM_apply, fourierCoeff_synthesizeL2]
    by_cases h : n 0 = r <;> simp [masked, h, ← coefficientCLM_apply]

private theorem axisLinear_coeff (r : ℤ) (f : CellL2) (n : Index) :
    mFourierCoeff (axisLinear r f) n = masked r f n := fourierCoeff_synthesizeL2 _ (masked_summable r f) n

private theorem axisLinear_norm (r : ℤ) (f : CellL2) : ‖axisLinear r f‖ ≤ ‖f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← mass_eq_norm, ← mass_eq_norm f, mass, mass]
  simp only [axisLinear_coeff]
  exact (masked_summable r f).tsum_le_tsum (masked_le r f) (hasSum_sq_mFourierCoeff f).summable

/-- Retain precisely the modes with first Fourier coordinate r in physical L². -/
def axialL2Projection (r : ℤ) : CellL2 →L[ℂ] CellL2 :=
  (axisLinear r).mkContinuous 1 (fun f => by simpa only [one_mul] using axisLinear_norm r f)

theorem axialL2Projection_coeff (r : ℤ) (f : CellL2) (n : Index) :
    mFourierCoeff (axialL2Projection r f) n = if n 0 = r then mFourierCoeff f n else 0 :=
  axisLinear_coeff r f n

theorem axialL2Projection_norm_le (r : ℤ) (f : CellL2) : ‖axialL2Projection r f‖ ≤ ‖f‖ :=
  axisLinear_norm r f

/-- The L² projection may be transferred across the inner product. -/
theorem axialL2Projection_inner (r : ℤ) (f g : CellL2) :
    inner ℂ (axialL2Projection r f) g = inner ℂ f (axialL2Projection r g) := by
  have parseval (x y : CellL2) : HasSum (fun n => conj (mFourierCoeff x n) *
      mFourierCoeff y n) (inner ℂ x y) := by
    simpa only [L2.inner_def, RCLike.inner_apply'] using hasSum_prod_mFourierCoeff x y
  apply (parseval _ _).unique
  apply (parseval f (axialL2Projection r g)).congr_fun
  intro n
  by_cases h : n 0 = r <;> simp [axialL2Projection_coeff, h]

private def axisAmbient (k : Phase) (r : ℤ) : formGraph k →L[ℂ] FormAmbient :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Option (Fin 3) => CellL2)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun t : Option (Fin 3) =>
      (axialL2Projection r).comp ((PiLp.proj 2 _ t).comp (formGraph k).subtypeL)))

private theorem axisAmbient_apply (k : Phase) (r : ℤ) (u : formGraph k) (t : Option (Fin 3)) :
    axisAmbient k r u t = axialL2Projection r (u.1 t) := rfl

/-- Axial projection on the graph of the shifted gradient at any real phase. -/
def axialProjectionAt (k : Phase) (r : ℤ) : formGraph k →L[ℂ] formGraph k :=
  (axisAmbient k r).codRestrict (formGraph k) (fun u => (mem_formGraph k _).mpr (by
    intro j n
    simp only [axisAmbient_apply, axialL2Projection_coeff]
    by_cases h : n 0 = r <;> simp [h, (mem_formGraph k _).mp u.property j n]))

/-- On the fixed phase-zero Hilbert space of the complex pencil. -/
abbrev axialProjection (r : ℤ) := axialProjectionAt 0 r

theorem axialProjection_value (k : Phase) (r : ℤ) (u : formGraph k) :
    formGraphValue k (axialProjectionAt k r u) = axialL2Projection r (formGraphValue k u) :=
  axisAmbient_apply k r u none

theorem axialProjection_grad (k : Phase) (r : ℤ) (u : formGraph k) (j : Fin 3) :
    formGraphGrad k j (axialProjectionAt k r u) = axialL2Projection r (formGraphGrad k j u) :=
  axisAmbient_apply k r u (some j)

theorem axialProjection_value_coeff (k : Phase) (r : ℤ) (u : formGraph k) (n : Index) :
    mFourierCoeff (formGraphValue k (axialProjectionAt k r u)) n =
      if n 0 = r then mFourierCoeff (formGraphValue k u) n else 0 := by
  rw [axialProjection_value, axialL2Projection_coeff]

theorem axialProjection_grad_coeff (k : Phase) (r : ℤ) (u : formGraph k) (j : Fin 3) (n : Index) :
    mFourierCoeff (formGraphGrad k j (axialProjectionAt k r u)) n =
      if n 0 = r then mFourierCoeff (formGraphGrad k j u) n else 0 := by
  rw [axialProjection_grad, axialL2Projection_coeff]

/-- On one axial slice the first shifted derivative is a scalar multiple
of the value, with the full physical momentum 2πr + k₁. -/
theorem axialProjection_first_grad (k : Phase) (r : ℤ) (u : formGraph k) :
    formGraphGrad k 0 (axialProjectionAt k r u) =
      ((2 * Real.pi * r + k 0 : ℝ) : ℂ) • formGraphValue k (axialProjectionAt k r u) := by
  apply l2_ext
  intro n
  rw [axialProjection_grad_coeff, ← coefficientCLM_apply n (_ • _), map_smul,
    coefficientCLM_apply, axialProjection_value_coeff]
  by_cases h : n 0 = r
  · have hc : mFourierCoeff (formGraphGrad k 0 u) n =
        (momentum k n 0 : ℂ) * mFourierCoeff (formGraphValue k u) n :=
      (mem_formGraph k _).mp u.property 0 n
    simp [h, hc, momentum]
  · simp [h]

private theorem axisGraph_coord (k : Phase) (r : ℤ) (u : formGraph k) (t : Option (Fin 3)) :
    (axialProjectionAt k r u).1 t = axialL2Projection r (u.1 t) := axisAmbient_apply k r u t

theorem axialProjection_idempotent (k : Phase) (r : ℤ) (u : formGraph k) :
    axialProjectionAt k r (axialProjectionAt k r u) = axialProjectionAt k r u := by
  apply Subtype.ext
  ext1 t
  rw [axisGraph_coord, axisGraph_coord]
  apply l2_ext
  intro n
  by_cases h : n 0 = r <;> simp [axialL2Projection_coeff, h]

theorem axialProjection_norm_le (k : Phase) (r : ℤ) (u : formGraph k) :
    ‖axialProjectionAt k r u‖ ≤ ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [formGraph_norm_sq, formGraph_norm_sq]
  have coord (t : Option (Fin 3)) : ‖(axialProjectionAt k r u).1 t‖^2 ≤ ‖u.1 t‖^2 := by
    rw [axisGraph_coord]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (axialL2Projection_norm_le r _)
  exact add_le_add (coord none) (Finset.sum_le_sum (fun j _ => coord (some j)))

theorem axialProjection_inner (k : Phase) (r : ℤ) (u v : formGraph k) :
    inner ℂ (axialProjectionAt k r u) v = inner ℂ u (axialProjectionAt k r v) := by
  change inner ℂ (axialProjectionAt k r u).1 v.1 = inner ℂ u.1 (axialProjectionAt k r v).1
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun t _ => by rw [axisGraph_coord, axisGraph_coord, axialL2Projection_inner]

/-- A nonzero form-domain vector has positive Fourier mass in some axial slice. -/
theorem exists_axialProjection_value_ne_zero (k : Phase) (u : formGraph k) (hu : u ≠ 0) :
    ∃ r : ℤ, formGraphValue k (axialProjectionAt k r u) ≠ 0 := by
  by_contra! hall
  have hz (n : Index) : mFourierCoeff (formGraphValue k u) n = 0 := by
    have h := axialProjection_value_coeff k (n 0) u n
    simp only [hall, ← coefficientCLM_apply n (0 : CellL2), map_zero, ite_true] at h
    exact h.symm
  apply hu
  apply Subtype.ext
  ext1 t
  apply l2_ext
  intro n
  change mFourierCoeff (u.1 t) n = mFourierCoeff (0 : CellL2) n
  rw [← coefficientCLM_apply n (0 : CellL2), map_zero]
  cases t with
  | none => exact hz n
  | some j =>
    rw [(mem_formGraph k _).mp u.property j n]
    change _ * mFourierCoeff (formGraphValue k u) n = 0
    rw [hz, mul_zero]

end PeriodicAcoustic
