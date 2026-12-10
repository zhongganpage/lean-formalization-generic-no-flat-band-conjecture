import PeriodicAcoustic.Class53ResolventSelfAdjoint
import PeriodicAcoustic.Class53RetainedResolventConvergence
import PeriodicAcoustic.Class53ThresholdTrials

/-! Spectral count stability for the actual retained physical
matrix-square resolvents. -/

noncomputable section

open Filter UnitAddTorus
open scoped Topology InnerProductSpace

namespace PeriodicAcoustic.Class53

attribute [local instance] circleHaarMeasureSpace
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1200000 in
/-- At a strict positive resolvent threshold, the retained physical
operators eventually have the same variational spectral count as the
full operator. The Fourier sets may exhaust the lattice in any order. -/
theorem eventually_retainedMatrixResolvent_thresholdCount_eq
    {ι σ : Type*} [Fintype ι] (D : WeightedMatrixSquares ι)
    (hHerm : D.constant.IsHermitian)
    (s : Filter σ) (F : σ → Finset Index) (hExhaust : ∀ r, ∀ᶠ n in s, r ∈ F n)
    (k : Phase) {a : ℝ} (ha : 0 < a) (hC : ConstantMatrixLower D.constant a)
    (shift : ℝ) (hShift : a ≤ shift) {τ : ℝ} (hτ : 0 < τ)
    (hGap : τ ∉ spectrum ℝ (matrixResolvent D k ha hC shift hShift)) :
    ∀ᶠ n in s, resolventThresholdCount τ (retainedMatrixResolvent D (F n) k ha hC shift hShift) =
      resolventThresholdCount τ (matrixResolvent D k ha hC shift hShift) := by
  have hMode : mFourierBasis (0 : Index) ≠ 0 := by
    intro hz
    have h := mFourierBasis.orthonormal.norm_eq_one (0 : Index)
    simp [hz] at h
  have : Nontrivial CellL2 := ⟨⟨mFourierBasis (0 : Index),0,hMode⟩⟩
  have hNorm : Tendsto (fun n => retainedMatrixResolvent D (F n) k ha hC shift hShift) s
      (𝓝 (matrixResolvent D k ha hC shift hShift)) :=
    retainedMatrixResolvents_tendsto D s F hExhaust k ha hC shift hShift
  exact eventually_resolventThresholdCount_eq hNorm
    (Eventually.of_forall fun n => retainedMatrixResolvent_isSelfAdjoint
      D hHerm (F n) k ha hC shift hShift)
    (matrixResolvent_isSelfAdjoint D hHerm k ha hC shift hShift)
    (Eventually.of_forall fun n => retainedMatrixResolvent_isCompactOperator
      D (F n) k ha hC shift hShift)
    (matrixResolvent_isCompactOperator D k ha hC shift hShift) hτ hGap

end PeriodicAcoustic.Class53
