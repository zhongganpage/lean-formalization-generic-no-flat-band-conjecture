import PeriodicAcoustic.Class197FlowOrthogonal
import PeriodicAcoustic.Class197FlowCompleteness
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! The complete orthogonal sum of the Bloch-return flow modes. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class197

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T θ : ℝ} (U : BlochReturnFlow H T θ) (hT : 0 < T)

def flowModeRange (j : ℤ) : Submodule ℂ H := (flowModeProjection U hT j).toLinearMap.range

omit [CompleteSpace H] in
theorem flowProjection_mem_range (j : ℤ) (u : H) : flowProjection U j u ∈ flowModeRange U hT j :=
  ⟨u,rfl⟩

theorem isClosed_flowModeRange (j : ℤ) : IsClosed (flowModeRange U hT j : Set H) := by
  have he : (flowModeRange U hT j : Set H) = {u | flowModeProjection U hT j u = u} := by
    ext u
    constructor
    · rintro ⟨v,rfl⟩
      exact flowProjection_idempotent U hT j v
    · intro hu
      exact ⟨u,hu⟩
  rw [he]
  exact isClosed_eq (flowModeProjection U hT j).continuous continuous_id

theorem flowModeRange_orthogonalFamily :
    OrthogonalFamily ℂ (fun j => flowModeRange U hT j) (fun j => (flowModeRange U hT j).subtypeₗᵢ) := by
  intro i j hij x y
  obtain ⟨u,hu⟩ := x.property
  obtain ⟨v,hv⟩ := y.property
  change inner ℂ (x : H) (y : H) = 0
  rw [←hu,←hv]
  exact flowProjections_distinct_orthogonal U hT hij u v

/-- Every Hilbert vector has a complete orthogonal Fourier decomposition
into the period-average eigenspaces. -/
theorem flowModeRange_isHilbertSum :
    IsHilbertSum ℂ (fun j => flowModeRange U hT j) (fun j => (flowModeRange U hT j).subtypeₗᵢ) := by
  let _ (j : ℤ) : CompleteSpace (flowModeRange U hT j) := (isClosed_flowModeRange U hT j).completeSpace_coe
  let K := (⨆ j, flowModeRange U hT j).topologicalClosure
  have hK : IsClosed (K : Set H) := Submodule.isClosed_topologicalClosure _
  let _ : CompleteSpace K := hK.completeSpace_coe
  refine IsHilbertSum.mkInternal _ (flowModeRange_orthogonalFamily U hT) ?_
  change ⊤ ≤ K
  have hOrth : Kᗮ = ⊥ := by
    apply bot_unique
    intro u hu
    have hU : ∀ j : ℤ, inner ℂ u (flowProjection U j u) = 0 := by
      intro j
      apply (Submodule.mem_orthogonal' K u).mp hu
      apply Submodule.le_topologicalClosure _
      exact le_iSup (flowModeRange U hT) j (flowProjection_mem_range U hT j u)
    simp [eq_zero_of_inner_flowProjection_zero U hT u hU]
  exact (Submodule.orthogonal_eq_bot_iff.mp hOrth).symm.le

end PeriodicAcoustic.Class197
