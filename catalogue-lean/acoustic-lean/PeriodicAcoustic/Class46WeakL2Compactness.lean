import PeriodicAcoustic.Class46FlatEnergyCompactness
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual

/-! Bounded sequences on the physical cell have weakly convergent
subsequences. Countable Fourier modes make the L² space separable. -/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace UnitAddTorus
open scoped InnerProductSpace Topology

namespace PeriodicAcoustic.Class46

private theorem cellL2_separable : SeparableSpace CellL2 := by
  let W := Submodule.span ℂ (Set.range (mFourierBasis : Index → CellL2))
  have hW : IsSeparable (W : Set CellL2) := (Set.countable_range _).isSeparable.span
  have hDense : Dense (W : Set CellL2) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr mFourierBasis.dense_span
  exact isSeparable_univ_iff.mp (hDense.closure_eq ▸ hW.closure)

local instance WeakL2CompactnessCellSeparable : SeparableSpace CellL2 := cellL2_separable

/-- Sequential weak compactness of a bounded sequence in the physical
cell. The pairing is linear in the testing vector. -/
theorem exists_cellL2_weak_subseq (u : ℕ → CellL2) {C : ℝ} (hC : ∀ j, ‖u j‖ ≤ C) :
    ∃ v : CellL2, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ w : CellL2, Tendsto (fun j => inner ℂ (u (σ j)) w) atTop (𝓝 (inner ℂ v w)) := by
  let f (j : ℕ) := (InnerProductSpace.toDual ℂ CellL2 (u j)).toWeakDual
  have hf (j : ℕ) : f j ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ CellL2) C := by
    change InnerProductSpace.toDual ℂ CellL2 (u j) ∈ Metric.closedBall (0 : StrongDual ℂ CellL2) C
    simpa only [Metric.mem_closedBall,dist_zero_right,LinearIsometryEquiv.norm_map] using hC j
  obtain ⟨g,_,σ,hσ,hlim⟩ :=
    (WeakDual.isSeqCompact_closedBall ℂ CellL2 (0 : StrongDual ℂ CellL2) C) hf
  let v := (InnerProductSpace.toDual ℂ CellL2).symm (WeakDual.toStrongDual g)
  refine ⟨v,σ,hσ,fun w => ?_⟩
  have hv := ((WeakDual.eval_continuous w).tendsto g).comp hlim
  simpa only [Function.comp_def,f,v,StrongDual.toWeakDual_apply,InnerProductSpace.toDual_apply_apply,
    InnerProductSpace.toDual_symm_apply,WeakDual.toStrongDual_apply] using hv

end PeriodicAcoustic.Class46
