import PeriodicAcoustic.Class65MiddleRotatedPartition
import PeriodicAcoustic.Class65MiddleRotationOperator
import PeriodicAcoustic.Class63FiniteLiftPartitionBlocks

/-! Transferring a finite block trial to the actual finite lift,
without altering their quantitative margin. -/

noncomputable section

open scoped InnerProductSpace

namespace PeriodicAcoustic.Class65.MiddleWindowRow

open PeriodicAcoustic.Class63 PeriodicAcoustic.Class59

private theorem finiteCoreRows_finrank_exact (S : Finset TransverseIndex) :
    Module.finrank ℂ (FiniteCoreRows S) = 4*S.card := by
  rw [finrank_euclideanSpace]
  simp

private theorem transfer_trial_space {X Y : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] (J : X →ₗ[ℂ] Y) (hJ : Function.Injective J)
    (P₀ : Submodule ℂ X) (n : ℕ) (hDim : Module.finrank ℂ P₀ = n)
    (Q : Y → Prop) (hQ : ∀ u : P₀, Q (J u.val)) :
    ∃ P : Submodule ℂ Y, Module.finrank ℂ P = n ∧ ∀ u : P, Q u.val := by
  let L := J.comp P₀.subtype
  have hL : Function.Injective L := hJ.comp Subtype.val_injective
  refine ⟨L.range,(LinearMap.finrank_range_of_inj hL).trans hDim,?_⟩
  intro u
  obtain ⟨w,hw⟩ := LinearMap.mem_range.mp u.prop
  rw [← hw]
  exact hQ w

private def blockToFiniteLift (F T S : Finset TransverseIndex) (hF : F ⊆ S) (hT : T ⊆ S)
    (hDisj : Disjoint F T) (hCover : F ∪ T = S) :
    ExteriorSpace F × ExteriorSpace T →ₗ[ℂ] FiniteLiftRows S :=
  (rotatedToLiteralLift S).toLinearMap.comp
    (finiteRowsPartitionEquiv (ι := LiftRow) F T S hF hT hDisj hCover).toLinearMap

private theorem blockToFiniteLift_apply
    (F T S : Finset TransverseIndex) (hF : F ⊆ S) (hT : T ⊆ S)
    (hDisj : Disjoint F T) (hCover : F ∪ T = S) (w : ExteriorSpace F × ExteriorSpace T) :
    blockToFiniteLift F T S hF hT hDisj hCover w =
      rotatedToLiteralLift S (finiteRowsPartitionEquiv (ι := LiftRow) F T S hF hT hDisj hCover w) :=
  rfl

private theorem blockToFiniteLift_injective
    (F T S : Finset TransverseIndex) (hF : F ⊆ S) (hT : T ⊆ S)
    (hDisj : Disjoint F T) (hCover : F ∪ T = S) :
    Function.Injective (blockToFiniteLift F T S hF hT hDisj hCover) :=
  (rotatedToLiteralLift S).injective.comp
    (finiteRowsPartitionEquiv (ι := LiftRow) F T S hF hT hDisj hCover).injective

private theorem blockToFiniteLift_norm_sq
    (F T S : Finset TransverseIndex) (hF : F ⊆ S) (hT : T ⊆ S)
    (hDisj : Disjoint F T) (hCover : F ∪ T = S) (w : ExteriorSpace F × ExteriorSpace T) :
    ‖blockToFiniteLift F T S hF hT hDisj hCover w‖^2 = ‖w.1‖^2+‖w.2‖^2 := by
  let z := finiteRowsPartitionEquiv (ι := LiftRow) F T S hF hT hDisj hCover w
  calc
    _ = ‖z‖^2 := congrArg (·^2) ((rotatedToLiteralLift S).norm_map z)
    _ = (inner ℂ z z).re := norm_sq_eq_re_inner (𝕜 := ℂ) z
    _ = (inner ℂ w.1 w.1+inner ℂ w.2 w.2).re :=
      congrArg Complex.re (finiteRowsPartitionEquiv_inner F T S hF hT hDisj hCover w w)
    _ = _ := (Complex.add_re _ _).trans
      (congrArg₂ (· + ·) (norm_sq_eq_re_inner (𝕜 := ℂ) w.1).symm
        (norm_sq_eq_re_inner (𝕜 := ℂ) w.2).symm)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
private theorem blockToFiniteLift_pairing (r : MiddleWindowRow) (e : ℝ)
    (F T S : Finset TransverseIndex) (hF : F ⊆ S) (hT : T ⊆ S)
    (hDisj : Disjoint F T) (hCover : F ∪ T = S) (w : ExteriorSpace F × ExteriorSpace T) :
    (inner ℂ w.1 (r.exteriorOperator e F w.1+annulusExteriorCross F T w.2)).re +
      (inner ℂ w.2 ((annulusExteriorCross F T).adjoint w.1+r.exteriorOperator e T w.2)).re =
      (inner ℂ (blockToFiniteLift F T S hF hT hDisj hCover w)
        (finiteLiftOperator S r.liftPhaseRow e (blockToFiniteLift F T S hF hT hDisj hCover w))).re := by
  let z := finiteRowsPartitionEquiv (ι := LiftRow) F T S hF hT hDisj hCover w
  have hBlocks := r.exteriorOperator_partition_quadratic e F T S hF hT hDisj hCover w
  have hRotate := congrArg Complex.re (r.rotatedToLiteralLift_inner e S z)
  have hArg := congrArg
    (fun x : FiniteLiftRows S => (inner ℂ x (finiteLiftOperator S r.liftPhaseRow e x)).re)
    (blockToFiniteLift_apply F T S hF hT hDisj hCover w)
  exact hBlocks.symm.trans (hRotate.trans hArg.symm)

set_option maxRecDepth 4096 in
theorem annulusPositiveBlock_to_finiteLift (r : MiddleWindowRow) (e : ℝ)
    (F T S : Finset TransverseIndex) (hF : F ⊆ S) (hT : T ⊆ S)
    (hDisj : Disjoint F T) (hCover : F ∪ T = S)
    (d : ℝ) (P₀ : Submodule ℂ (ExteriorSpace F × ExteriorSpace T))
    (hDim : Module.finrank ℂ P₀ = 4*F.card+4*T.card)
    (hGap : ∀ w : P₀, d*(‖w.val.1‖^2+‖w.val.2‖^2) ≤
      (inner ℂ w.val.1 (r.exteriorOperator e F w.val.1+annulusExteriorCross F T w.val.2)).re +
      (inner ℂ w.val.2 ((annulusExteriorCross F T).adjoint w.val.1+r.exteriorOperator e T w.val.2)).re) :
    ∃ P : Submodule ℂ (FiniteLiftRows S), Module.finrank ℂ P = Module.finrank ℂ (FiniteCoreRows S) ∧
      ∀ u : P, d*‖u.val‖^2 ≤
        (inner ℂ u.val (finiteLiftOperator S r.liftPhaseRow e u.val)).re := by
  let J := blockToFiniteLift F T S hF hT hDisj hCover
  have hJ : Function.Injective J := blockToFiniteLift_injective F T S hF hT hDisj hCover
  have hDim' : Module.finrank ℂ P₀ = Module.finrank ℂ (FiniteCoreRows S) := by
    rw [hDim,← finiteCoreRows_finrank_exact F,← finiteCoreRows_finrank_exact T]
    exact finiteCoreRows_finrank_partition F T S hF hT hDisj hCover
  refine transfer_trial_space J hJ P₀ _ hDim'
    (fun x => d*‖x‖^2 ≤ (inner ℂ x (finiteLiftOperator S r.liftPhaseRow e x)).re) fun w => ?_
  have hNorm : ‖J w.val‖^2 = ‖w.val.1‖^2+‖w.val.2‖^2 :=
    blockToFiniteLift_norm_sq F T S hF hT hDisj hCover w.val
  calc
    _ = d*(‖w.val.1‖^2+‖w.val.2‖^2) := congrArg (d*·) hNorm
    _ ≤ _ := hGap w
    _ = _ := blockToFiniteLift_pairing r e F T S hF hT hDisj hCover w.val

end PeriodicAcoustic.Class65.MiddleWindowRow
