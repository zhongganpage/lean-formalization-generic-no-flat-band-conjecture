import PeriodicAcoustic.Class53RetainedResolventConvergence
import PeriodicAcoustic.Class53RetainedGapTransfer

/-! The strict physical gap persists along an exhaustion of retained
Fourier squares. -/

noncomputable section

open Filter UnitAddTorus
open scoped Topology InnerProductSpace

namespace PeriodicAcoustic.Class53

attribute [local instance] circleHaarMeasureSpace
set_option backward.isDefEq.respectTransparency false

private theorem retainedMatrixGraphOperator_shift_apply
    {ι : Type*} [Fintype ι] (D : WeightedMatrixSquares ι) (F : Finset Index)
    (k : Phase) (s E : ℝ) (u : formGraph k) :
    retainedMatrixGraphOperator D F k s u =
      retainedMatrixGraphOperator D F k (-E) u +
        ((E+s : ℝ) : ℂ) • (formGraphValue k).adjoint (formGraphValue k u) := by
  simp only [retainedMatrixGraphOperator,add_apply,smul_apply,matrixGraphMass,
    ContinuousLinearMap.comp_apply,Complex.ofReal_add,Complex.ofReal_neg,add_smul,neg_smul]
  abel

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2000 in
/-- If the full physical matrix-square resolvent has a strict gap at
an energy, sufficiently large retained comparisons have no weak
eigenvector at that energy on the entire form graph. -/
theorem eventually_retainedMatrixGraph_kernel_zero
    {ι σ : Type*} [Fintype ι] (D : WeightedMatrixSquares ι)
    (s : Filter σ) (F : σ → Finset Index) (hExhaust : ∀ r, ∀ᶠ n in s, r ∈ F n)
    (k : Phase) {a : ℝ} (ha : 0 < a) (hC : ConstantMatrixLower D.constant a)
    (shift : ℝ) (hShift : a ≤ shift) (E : ℝ)
    (hGap :
      let hFull := matrixGraphOperator_coercive D a hC k shift hShift
      let V := formGraphValue k
      let R := V.comp ((hFull.equiv ha).symm.toContinuousLinearMap.comp V.adjoint)
      IsUnit (1-((E+shift : ℝ) : ℂ) • R)) :
    ∀ᶠ n in s, ∀ u : formGraph k, retainedMatrixGraphOperator D (F n) k (-E) u = 0 → u = 0 := by
  let V := formGraphValue k
  let A (n : σ) := retainedMatrixGraphOperator D (F n) k shift
  let hN (n : σ) := retainedMatrixGraphOperator_coercive D a hC (F n) k shift hShift
  let K₀ := ((matrixGraphOperator_coercive D a hC k shift hShift).equiv ha).symm.toContinuousLinearMap
  let R := V.comp (K₀.comp V.adjoint)
  let K (n : σ) := ((hN n).equiv ha).symm.toContinuousLinearMap
  have hLeft (n : σ) : (K n).comp (A n) = 1 := by
    ext u : 1
    exact ((hN n).equiv ha).symm_apply_apply u
  have hNorm : Tendsto (fun n => V.comp ((K n).comp V.adjoint)) s (𝓝 R) :=
    retainedMatrixResolvents_tendsto D s F hExhaust k ha hC shift hShift
  have h := eventually_graph_kernel_zero_of_physical_resolvent_gap
    V A K hLeft R hNorm ((E+shift : ℝ) : ℂ) hGap
  filter_upwards [h] with n hn
  intro u hu
  apply hn u
  change retainedMatrixGraphOperator D (F n) k shift u = _
  rw [retainedMatrixGraphOperator_shift_apply D (F n) k shift E,hu,zero_add]

end PeriodicAcoustic.Class53
