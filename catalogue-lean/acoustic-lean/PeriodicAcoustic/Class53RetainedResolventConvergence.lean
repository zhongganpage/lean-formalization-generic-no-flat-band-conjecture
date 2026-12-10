import PeriodicAcoustic.Class53CompactGraphConvergence
import PeriodicAcoustic.Class53FiniteGraphCore
import PeriodicAcoustic.Class53GraphCoercivity

/-! Norm-resolvent convergence for the actual retained matrix squares. -/

noncomputable section

open Filter UnitAddTorus
open scoped Topology InnerProductSpace

namespace PeriodicAcoustic.Class53

attribute [local instance] circleHaarMeasureSpace
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1000000 in
private theorem formGraphValue_compact_at (k : Phase) :
    IsCompactOperator (formGraphValue k) := by
  have he : formGraphValue k =
      (formGraphValue 0).comp (formGraphShift k 0).toContinuousLinearMap := by
    ext u : 1
    change formGraphValue k u = formGraphValue 0 (formGraphShift k 0 u)
    rw [formGraphValue_shift]
  rw [he]
  exact isCompactOperator_formGraphValue.comp_clm (formGraphShift k 0).toContinuousLinearMap

set_option maxHeartbeats 1000000 in
/-- Every exhaustion of Fourier input labels gives norm convergence of
the actual retained lower resolvent to the full physical matrix-square
resolvent, with no added upper cutoff on physical input vectors. -/
theorem retainedMatrixResolvents_tendsto
    {ι σ : Type*} [Fintype ι] (D : WeightedMatrixSquares ι)
    (s : Filter σ) (F : σ → Finset Index) (hExhaust : ∀ r, ∀ᶠ n in s, r ∈ F n)
    (k : Phase) {a : ℝ} (ha : 0 < a) (hC : ConstantMatrixLower D.constant a)
    (shift : ℝ) (hShift : a ≤ shift) :
    let hN (n : σ) := retainedMatrixGraphOperator_coercive D a hC (F n) k shift hShift
    let hFull := matrixGraphOperator_coercive D a hC k shift hShift
    let V := formGraphValue k
    Tendsto (fun n => V.comp (((hN n).equiv ha).symm.toContinuousLinearMap.comp V.adjoint)) s
      (𝓝 (V.comp ((hFull.equiv ha).symm.toContinuousLinearMap.comp V.adjoint))) := by
  let A (n : σ) := retainedMatrixGraphOperator D (F n) k shift
  let A₀ := matrixGraphOperator D k shift
  obtain ⟨B,hB⟩ := exists_uniform_retainedMatrixGraphOperator_norm_le D k shift
  have hAgree : ∀ u ∈ finiteMatrixGraphCore k, ∀ᶠ n in s, A n u = A₀ u := by
    rintro u ⟨P,hP⟩
    exact eventually_retainedMatrixGraphOperator_eq_of_supported
      D s F hExhaust k shift P u hP
  exact coercive_compact_resolvents_tendsto_of_eventual_dense_agreement
    (formGraphValue k) (formGraphValue_compact_at k) A A₀
    (finiteMatrixGraphCore k) (dense_finiteMatrixGraphCore k) (max B 0) (le_max_right ..)
    (Eventually.of_forall fun n => (hB (F n)).trans (le_max_left ..))
    hAgree ha (fun n => retainedMatrixGraphOperator_coercive D a hC (F n) k shift hShift)
    (matrixGraphOperator_coercive D a hC k shift hShift)

end PeriodicAcoustic.Class53
