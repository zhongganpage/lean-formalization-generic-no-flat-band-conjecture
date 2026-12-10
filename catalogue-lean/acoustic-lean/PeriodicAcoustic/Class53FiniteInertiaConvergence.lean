import PeriodicAcoustic.Class53GraphInertiaAtEnergy
import PeriodicAcoustic.Class53RetainedSpectralCount
import PeriodicAcoustic.Class53RetainedLowerInertia
import PeriodicAcoustic.Class53UpperRitzDensity
import PeriodicAcoustic.Class53UpperInertiaComparison
import PeriodicAcoustic.Class53NegativeCountOrder
import PeriodicAcoustic.Class53RetainedFiniteKernel
import PeriodicAcoustic.Class53RetainedPhysicalGap

/-! Matching finite inertias at a strict physical resolvent gap. -/

noncomputable section

open Filter UnitAddTorus Matrix
open scoped Topology InnerProductSpace

namespace PeriodicAcoustic.Class53

attribute [local instance] circleHaarMeasureSpace
set_option backward.isDefEq.respectTransparency false

private theorem eventually_not_mem_resolvent_spectrum
    {σ : Type*} {s : Filter σ} (R : σ → CellL2 →L[ℂ] CellL2) (R₀ : CellL2 →L[ℂ] CellL2)
    (hNorm : Tendsto R s (𝓝 R₀)) (τ : ℝ) (hGap : τ ∉ spectrum ℝ R₀) :
    ∀ᶠ n in s, τ ∉ spectrum ℝ (R n) := by
  let U := {T : CellL2 →L[ℂ] CellL2 | IsUnit (algebraMap ℝ (CellL2 →L[ℂ] CellL2) τ-T)}
  have hU : IsOpen U := Units.isOpen.preimage (continuous_const.sub continuous_id)
  have h₀ : R₀ ∈ U := spectrum.notMem_iff.mp hGap
  exact (hNorm.eventually (hU.mem_nhds h₀)).mono fun n hn => spectrum.notMem_iff.mpr hn

private theorem matrixGraphQuadratic_at_energy
    {ι : Type*} [Fintype ι] (D : WeightedMatrixSquares ι) (k : Phase)
    (shift E : ℝ) (u : formGraph k) :
    (inner ℂ u (matrixGraphOperator D k (-E) u)).re =
      (inner ℂ u (matrixGraphOperator D k shift u)).re-
        (E+shift)*‖formGraphValue k u‖^2 := by
  rw [matrixGraphOperator_quadratic,matrixGraphOperator_quadratic]
  ring

private theorem retainedMatrixGraphQuadratic_at_energy
    {ι : Type*} [Fintype ι] (D : WeightedMatrixSquares ι) (F : Finset Index)
    (k : Phase) (shift E : ℝ) (u : formGraph k) :
    (inner ℂ u (retainedMatrixGraphOperator D F k (-E) u)).re =
      (inner ℂ u (retainedMatrixGraphOperator D F k shift u)).re-
        (E+shift)*‖formGraphValue k u‖^2 := by
  rw [retainedMatrixGraphOperator_quadratic,retainedMatrixGraphOperator_quadratic]
  ring

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 2400 in
/-- At a strict physical gap the exact upper and lower matrices of
Class 53 eventually have the same negative count as the full physical
fibre. The hypothesis on the exterior holds for every exhaustion once
all the finitely many low diagonal labels have entered. -/
theorem eventually_equal_finite_negative_counts_at_resolvent_gap
    {ι σ : Type*} [Fintype ι] (D : WeightedMatrixSquares ι)
    (hHerm : D.constant.IsHermitian)
    (s : Filter σ) (F : σ → Finset Index) (hExhaust : ∀ r, ∀ᶠ n in s, r ∈ F n)
    (k : Phase) {a : ℝ} (ha : 0 < a) (hC : ConstantMatrixLower D.constant a)
    (shift : ℝ) (hShift : a ≤ shift) (E : ℝ) (hE : 0 ≤ E)
    (hExterior : ∀ᶠ n in s, ∀ r ∉ F n, E < constantMatrixDiagonal D.constant k r)
    (hGap : (E+shift)⁻¹ ∉ spectrum ℝ (matrixResolvent D k ha hC shift hShift)) :
    let N := resolventThresholdCount (E+shift)⁻¹ (matrixResolvent D k ha hC shift hShift)
    ∀ᶠ n in s,
      let hL := finiteMatrixSquareMatrix_isHermitian D k E (F n)
        (fun j => retainedMatrixOutputs (D.factor j) (F n))
      let hU := finiteMatrixSquareMatrix_isHermitian D k E (F n)
        (fun j => matrixReachedOutputs (D.factor j) (F n))
      {i | hL.eigenvalues i < 0}.ncard = N ∧ {i | hU.eigenvalues i < 0}.ncard = N := by
  let V := formGraphValue k
  let p := E+shift
  let R₀ := matrixResolvent D k ha hC shift hShift
  let R (n : σ) := retainedMatrixResolvent D (F n) k ha hC shift hShift
  let N := resolventThresholdCount p⁻¹ R₀
  have hp : 0 < p := add_pos_of_nonneg_of_pos hE (ha.trans_le hShift)
  have hNorm : Tendsto R s (𝓝 R₀) := retainedMatrixResolvents_tendsto D s F hExhaust k ha hC shift hShift
  have hGapEventually := eventually_not_mem_resolvent_spectrum R R₀ hNorm p⁻¹ hGap
  have hCountEventually := eventually_retainedMatrixResolvent_thresholdCount_eq
    D hHerm s F hExhaust k ha hC shift hShift (inv_pos.mpr hp) hGap
  let A₀ := matrixGraphOperator D k shift
  let hA₀ := matrixGraphOperator_coercive D a hC k shift hShift
  let K₀ := (hA₀.equiv ha).symm.toContinuousLinearMap
  have hInv₀ : A₀.comp K₀ = 1 := by
    ext u : 1
    exact (hA₀.equiv ha).apply_symm_apply u
  obtain ⟨⟨U,hFinite,hDimension,hU⟩,_⟩ :=
    exists_maximal_graphPencilNegativeTrial_of_resolvent_gap V A₀ K₀
      (matrixGraphOperator D k (-E)) hInv₀
      (matrixGraphOperator_isSelfAdjoint D hHerm k shift).isSymmetric ha.le hA₀
      (matrixResolvent_isSelfAdjoint D hHerm k ha hC shift hShift)
      (matrixResolvent_isCompactOperator D k ha hC shift hShift)
      hp hGap (matrixGraphQuadratic_at_energy D k shift E)
  have hEnergy : ∀ u ∈ U, u ≠ 0 →
      matrixWeakEnergy D.field (formGraphEquiv k u)-E*‖formGraphValue k u‖^2 < 0 := by
    intro u hu hn
    have h := hU u hu hn
    rw [matrixGraphOperator_quadratic,neg_mul,← sub_eq_add_neg] at h
    exact h
  obtain ⟨P,hRitz⟩ := exists_upperMatrix_negative_count_ge_trial D k E U hEnergy
  filter_upwards [hGapEventually,hCountEventually,hExterior,
    eventually_finset_subset_of_exhaustion s F hExhaust P] with n hnGap hnCount hnExterior hnP
  let A := retainedMatrixGraphOperator D (F n) k shift
  let hA := retainedMatrixGraphOperator_coercive D a hC (F n) k shift hShift
  let K := (hA.equiv ha).symm.toContinuousLinearMap
  have hInv : A.comp K = 1 := by
    ext u : 1
    exact (hA.equiv ha).apply_symm_apply u
  obtain ⟨⟨W,hFiniteW,hDimensionW,hW⟩,hMaxW⟩ :=
    exists_maximal_graphPencilNegativeTrial_of_resolvent_gap V A K
      (retainedMatrixGraphOperator D (F n) k (-E)) hInv
      (retainedMatrixGraphOperator_isSelfAdjoint D hHerm (F n) k shift).isSymmetric ha.le hA
      (retainedMatrixResolvent_isSelfAdjoint D hHerm (F n) k ha hC shift hShift)
      (retainedMatrixResolvent_isCompactOperator D (F n) k ha hC shift hShift)
      hp hnGap (retainedMatrixGraphQuadratic_at_energy D (F n) k shift E)
  let L (j : ι) := retainedMatrixOutputs (D.factor j) (F n)
  let Uo (j : ι) := matrixReachedOutputs (D.factor j) (F n)
  let hL := finiteMatrixSquareMatrix_isHermitian D k E (F n) L
  let hUo := finiteMatrixSquareMatrix_isHermitian D k E (F n) Uo
  have hLower : {i | hL.eigenvalues i < 0}.ncard = N := by
    have hCount : resolventThresholdCount p⁻¹ (R n) = N := hnCount
    have hr : Module.finrank ℂ W = N := hDimensionW.trans hCount
    exact finite_lower_negative_count_eq_of_retained_trials D (F n) k E N hnExterior W hr hW
      (fun T _ hT => (hMaxW T hT).trans_eq hCount)
  have hOrder : ∀ x : (F n) → ℂ,
      (star x ⬝ᵥ finiteMatrixSquareMatrix D k E (F n) L *ᵥ x).re ≤
        (star x ⬝ᵥ finiteMatrixSquareMatrix D k E (F n) Uo *ᵥ x).re :=
    finiteMatrixSquareMatrix_quadratic_le_of_outputs_subset D k E (F n) L Uo
      (fun j => Finset.filter_subset _ _)
  have hAtLeast : N ≤ {i | hUo.eigenvalues i < 0}.ncard := by
    calc
      N = Module.finrank ℂ U := hDimension.symm
      _ ≤ _ := hRitz (F n) hnP
  have hAtMost : {i | hUo.eigenvalues i < 0}.ncard ≤ N :=
    (matrix_negative_count_le_of_quadratic_order hL hUo hOrder).trans_eq hLower
  exact ⟨hLower,le_antisymm hAtMost hAtLeast⟩

private theorem unit_one_sub_real_smul_of_spectrum_gap
    (R : CellL2 →L[ℂ] CellL2) {p : ℝ} (hp : 0 < p)
    (hGap : p⁻¹ ∉ spectrum ℝ R) : IsUnit (1-(p : ℂ) • R) := by
  let m := algebraMap ℝ (CellL2 →L[ℂ] CellL2)
  have hUnit : IsUnit (m p⁻¹-R) := spectrum.notMem_iff.mp hGap
  have hpUnit : IsUnit (m p) := (isUnit_iff_ne_zero.mpr hp.ne').map m
  have hScalar : m p * R = (p : ℂ) • R := by
    change algebraMap ℝ (CellL2 →L[ℂ] CellL2) p * R = _
    rw [← Algebra.smul_def]
    rfl
  have hEq : m p*(m p⁻¹-R) = 1-(p : ℂ) • R := by
    rw [mul_sub,← map_mul,mul_inv_cancel₀ hp.ne',map_one,hScalar]
  exact hEq ▸ hpUnit.mul hUnit

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 2400 in
/-- At a strict physical fibre gap, the actual finite upper and lower
inertias eventually match and both endpoint matrices are nonsingular. -/
theorem eventually_equal_finite_inertias_at_resolvent_gap
    {ι σ : Type*} [Fintype ι] (D : WeightedMatrixSquares ι)
    (hHerm : D.constant.IsHermitian)
    (s : Filter σ) (F : σ → Finset Index) (hExhaust : ∀ r, ∀ᶠ n in s, r ∈ F n)
    (k : Phase) {a : ℝ} (ha : 0 < a) (hC : ConstantMatrixLower D.constant a)
    (shift : ℝ) (hShift : a ≤ shift) (E : ℝ) (hE : 0 ≤ E)
    (hExterior : ∀ᶠ n in s, ∀ r ∉ F n, E < constantMatrixDiagonal D.constant k r)
    (hGap : (E+shift)⁻¹ ∉ spectrum ℝ (matrixResolvent D k ha hC shift hShift)) :
    let N := resolventThresholdCount (E+shift)⁻¹ (matrixResolvent D k ha hC shift hShift)
    ∀ᶠ n in s,
      let hL := finiteMatrixSquareMatrix_isHermitian D k E (F n)
        (fun j => retainedMatrixOutputs (D.factor j) (F n))
      let hU := finiteMatrixSquareMatrix_isHermitian D k E (F n)
        (fun j => matrixReachedOutputs (D.factor j) (F n))
      {i | hL.eigenvalues i < 0}.ncard = N ∧ {i | hU.eigenvalues i < 0}.ncard = N ∧
        (∀ i, hL.eigenvalues i ≠ 0) ∧ ∀ i, hU.eigenvalues i ≠ 0 := by
  have hp : 0 < E+shift := add_pos_of_nonneg_of_pos hE (ha.trans_le hShift)
  have hUnit := unit_one_sub_real_smul_of_spectrum_gap
    (matrixResolvent D k ha hC shift hShift) hp hGap
  have hCount := eventually_equal_finite_negative_counts_at_resolvent_gap
    D hHerm s F hExhaust k ha hC shift hShift E hE hExterior hGap
  have hKernel := eventually_retainedMatrixGraph_kernel_zero
    D s F hExhaust k ha hC shift hShift E hUnit
  filter_upwards [hCount,hKernel] with n hn hk
  let L (j : ι) := retainedMatrixOutputs (D.factor j) (F n)
  let U (j : ι) := matrixReachedOutputs (D.factor j) (F n)
  let hL := finiteMatrixSquareMatrix_isHermitian D k E (F n) L
  let hU := finiteMatrixSquareMatrix_isHermitian D k E (F n) U
  have hLzero : ∀ i, hL.eigenvalues i ≠ 0 :=
    finite_lower_eigenvalues_ne_zero_of_retained_kernel_zero D hHerm (F n) k E hk
  have hOrder : ∀ x : (F n) → ℂ,
      (star x ⬝ᵥ finiteMatrixSquareMatrix D k E (F n) L *ᵥ x).re ≤
        (star x ⬝ᵥ finiteMatrixSquareMatrix D k E (F n) U *ᵥ x).re :=
    finiteMatrixSquareMatrix_quadratic_le_of_outputs_subset D k E (F n) L U
      (fun j => Finset.filter_subset _ _)
  exact ⟨hn.1,hn.2,hLzero,
    upper_eigenvalues_nonzero_of_quadratic_order_and_equal_count hL hU hOrder
      (hn.2.trans hn.1.symm) hLzero⟩

end PeriodicAcoustic.Class53
