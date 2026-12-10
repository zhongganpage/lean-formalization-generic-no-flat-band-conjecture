import PeriodicAcoustic.Class53ConstantLower
import PeriodicAcoustic.Class53FiniteInertiaConvergence
import PeriodicAcoustic.Class53LatticeFloor
import PeriodicAcoustic.Class53PhysicalResolvent
import PeriodicAcoustic.Class53RealTensorSquares
import PeriodicAcoustic.TrigWindow

/-! Exact positive-square certificates for the original real Bloch fibre. -/

noncomputable section

open Filter UnitAddTorus Matrix
open scoped BigOperators ComplexOrder

namespace PeriodicAcoustic.Class53

attribute [local instance] circleHaarMeasureSpace

/-- The exact constant diagonal seed is eventually present in every
Fourier exhaustion. No additional condition on the exhaustion is needed. -/
theorem eventually_strict_constantMatrix_exterior
    {σ : Type*} (s : Filter σ) (F : σ → Finset Index)
    (hExhaust : ∀ r, ∀ᶠ n in s, r ∈ F n) (C : MaterialMatrix)
    {a : ℝ} (ha : 0 < a) (hC : ConstantMatrixLower C a) (k : Phase) (E : ℝ) :
    ∀ᶠ n in s, ∀ r ∉ F n, E < constantMatrixDiagonal C k r := by
  obtain ⟨K,hK⟩ := exists_exact_constantComparisonSeed C a hC ha k E
  filter_upwards [eventually_finset_subset_of_exhaustion s F hExhaust
    (constantComparisonSeed C k E K)] with n hn
  exact fun r hr => lt_of_not_ge fun h => hr (hn ((hK r).mpr h))

/-- An exact square representation of the original real coefficient has
eventually matching nonsingular finite inertias at every omitted energy.
The shared count is taken in the original physical resolvent. -/
theorem eventually_equal_exact_inertias_at_real_fibre_gap
    {ι σ : Type*} [Fintype ι] (D : WeightedMatrixSquares ι)
    (hHerm : D.constant.IsHermitian)
    (A : TrigTensor) {b : ℝ} (hb : 0 < b) (hell : RealElliptic A.field b)
    (hField : ∀ x, D.field x = Matrix.of (fun i j => (A.field x i j : ℂ)))
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hC : ConstantMatrixLower D.constant a)
    (s : Filter σ) (F : σ → Finset Index) (hExhaust : ∀ r, ∀ᶠ n in s, r ∈ F n)
    (k : Phase) (E : ℝ) (hE : 0 ≤ E) (hGap : ¬ Present A.field k E) :
    let N := resolventThresholdCount (E+1)⁻¹ (fibreResolvent A.field A.boundedField b hb hell k)
    ∀ᶠ n in s,
      let hL := finiteMatrixSquareMatrix_isHermitian D k E (F n)
        (fun j => retainedMatrixOutputs (D.factor j) (F n))
      let hU := finiteMatrixSquareMatrix_isHermitian D k E (F n)
        (fun j => matrixReachedOutputs (D.factor j) (F n))
      {i | hL.eigenvalues i < 0}.ncard = N ∧ {i | hU.eigenvalues i < 0}.ncard = N ∧
        (∀ i, hL.eigenvalues i ≠ 0) ∧ ∀ i, hU.eigenvalues i ≠ 0 := by
  have hSpectralGap := matrixResolvent_inv_add_one_not_mem_spectrum_of_omitted
    D hHerm A.field A.boundedField A.field_symmetric hField k ha hC ha1 hb hell E hE hGap
  have hExterior := eventually_strict_constantMatrix_exterior s F hExhaust D.constant ha hC k E
  have hInertia := eventually_equal_finite_inertias_at_resolvent_gap
    D hHerm s F hExhaust k ha hC 1 ha1 E hE hExterior hSpectralGap
  dsimp only at hInertia ⊢
  rw [matrixResolvent_eq_fibreResolvent D hHerm A.field A.boundedField A.field_symmetric hField
    k ha hC ha1 hb hell] at hInertia
  exact hInertia

set_option maxHeartbeats 850000 in
/-- One exact positive Fourier-square field works for all real phases and
nonnegative strict gaps of a uniformly elliptic trigonometric tensor. -/
theorem exists_exact_inertia_certificates_for_realTensor
    {σ : Type*} (A : TrigTensor) {b : ℝ} (hb : 0 < b) (hell : RealElliptic A.field b)
    (s : Filter σ) (F : σ → Finset Index) (hExhaust : ∀ r, ∀ᶠ n in s, r ∈ F n) :
    ∃ (a : ℝ) (S : Finset Index) (D : WeightedMatrixSquares (Option S)),
      0 < a ∧ a ≤ 1 ∧ (D.constant-a • (1 : MaterialMatrix)).PosDef ∧
      (∀ x, D.field x = Matrix.of (fun i j => (A.field x i j : ℂ))) ∧
      ∀ (k : Phase) (E : ℝ), 0 ≤ E → ¬ Present A.field k E →
        let N := resolventThresholdCount (E+1)⁻¹ (fibreResolvent A.field A.boundedField b hb hell k)
        ∀ᶠ n in s,
          let hL := finiteMatrixSquareMatrix_isHermitian D k E (F n)
            (fun j => retainedMatrixOutputs (D.factor j) (F n))
          let hU := finiteMatrixSquareMatrix_isHermitian D k E (F n)
            (fun j => matrixReachedOutputs (D.factor j) (F n))
          {i | hL.eigenvalues i < 0}.ncard = N ∧ {i | hU.eigenvalues i < 0}.ncard = N ∧
            (∀ i, hL.eigenvalues i ≠ 0) ∧ ∀ i, hU.eigenvalues i ≠ 0 := by
  let a := min (b/4) 1
  have ha : 0 < a := lt_min (by positivity) (by norm_num)
  have ha1 : a ≤ 1 := min_le_right _ _
  have hab : 4*a ≤ b := by
    have h : a ≤ b/4 := min_le_left _ _
    linarith
  have h4a : RealElliptic A.field (4*a) := fun x v =>
    (mul_le_mul_of_nonneg_right hab (Finset.sum_nonneg fun i _ => sq_nonneg (v i))).trans
      (hell x v)
  obtain ⟨S,D,hReserve,hField⟩ := exists_exact_positiveSquares_of_realTensor A ha h4a
  have hC := constantMatrixLower_of_posDef_sub D.constant a hReserve
  have hHerm : D.constant.IsHermitian := by
    have hIdentity : (a • (1 : MaterialMatrix)).IsHermitian :=
      Matrix.isHermitian_one.smul (IsSelfAdjoint.all a)
    simpa only [sub_add_cancel] using hReserve.isHermitian.add hIdentity
  exact ⟨a,S,D,ha,ha1,hReserve,hField,fun k E hE hGap =>
    eventually_equal_exact_inertias_at_real_fibre_gap D hHerm A hb hell hField ha ha1 hC
      s F hExhaust k E hE hGap⟩

end PeriodicAcoustic.Class53
