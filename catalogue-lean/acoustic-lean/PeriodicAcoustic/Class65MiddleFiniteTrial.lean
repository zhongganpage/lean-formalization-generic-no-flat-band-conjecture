import PeriodicAcoustic.Class65MiddleFiniteTransfer
import PeriodicAcoustic.Class65MiddlePositiveCount

/-! Exact half-positive lower core inertia supplies the actual finite
lift trial with a uniform positive margin. -/

noncomputable section
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class65.MiddleWindowRow

open PeriodicAcoustic.Class63 PeriodicAcoustic.Class59

private theorem disjoint_annulusExterior (F S : Finset TransverseIndex) : Disjoint F (S \ F) :=
  Finset.disjoint_left.mpr (fun _ hm he => (Finset.mem_sdiff.mp he).2 hm)

set_option maxRecDepth 4096 in
theorem exists_uniform_literalFiniteLiftGap_of_positiveCount (r : MiddleWindowRow)
    (hr : r ∈ middleWindowRows) (hInertia : r.isAnalytic = false)
    (hCount : {j | 0 < (r.annulusLowerMatrix_isHermitian r.literalMiddleAnnulusCore).eigenvalues j}.ncard =
      4*r.literalMiddleAnnulusCore.card) :
    let F := r.literalMiddleAnnulusCore
    ∃ d > (0 : ℝ), ∀ e ∈ r.energies, ∀ S : Finset TransverseIndex, F ⊆ S →
      ∃ P : Submodule ℂ (FiniteLiftRows S), Module.finrank ℂ P = Module.finrank ℂ (FiniteCoreRows S) ∧
        ∀ u : P, d*‖u.val‖^2 ≤
          (inner ℂ u.val (finiteLiftOperator S r.liftPhaseRow e u.val)).re := by
  intro F
  obtain ⟨d,hd,hBlocks⟩ := r.exists_uniform_literalAnnulusBlockGap_of_positiveCount hr hInertia hCount
  refine ⟨d,hd,?_⟩
  intro e he S hS
  let T := S \ F
  have hFE : Disjoint F T := disjoint_annulusExterior F S
  obtain ⟨P,hDim,hGap⟩ := hBlocks e he T hFE
  exact r.annulusPositiveBlock_to_finiteLift e F T S hS
    Finset.sdiff_subset hFE (Finset.union_sdiff_of_subset hS) d P hDim hGap

end PeriodicAcoustic.Class65.MiddleWindowRow
