import PeriodicAcoustic.Class63FiniteLiftCopies
import PeriodicAcoustic.Class63FiniteExteriorSection
import PeriodicAcoustic.Class63ExteriorPositiveTrial

/-! The literal exterior compression has a uniformly positive trial
space given by the antisymmetric combination of its two copies. -/

noncomputable section

open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class63

open Class59

def finiteLiftAntiDiagonal (S : Finset TransverseIndex) :
    FiniteCoreRows S →ₗ[ℂ] FiniteLiftRows S :=
  (finiteLiftCopyEquiv S).symm.toLinearMap.comp exteriorAntiDiagonal

theorem finiteLiftAntiDiagonal_injective (S : Finset TransverseIndex) :
    Function.Injective (finiteLiftAntiDiagonal S) :=
  (finiteLiftCopyEquiv S).symm.injective.comp exteriorAntiDiagonal_injective

theorem finiteLiftAntiDiagonal_swap (S : Finset TransverseIndex) (x : FiniteCoreRows S)
    (r : LiftRow) (m : {m // m ∈ S}) :
    finiteLiftAntiDiagonal S x (exchangeLiftCopies r,m) = -finiteLiftAntiDiagonal S x (r,m) := by
  rcases r with ⟨b,r⟩
  change finiteLiftJoinCopies S (x,-x) ((!b,r),m) =
    -finiteLiftJoinCopies S (x,-x) ((b,r),m)
  cases b
  · rfl
  · change x (r,m) = -((-x) (r,m))
    simp only [PiLp.neg_apply,neg_neg]

theorem panelExteriorTrialGap_pos (i : Fin 7) :
    0 < panelExteriorDetuning i-15 :=
  sub_pos.mpr (panelExteriorDetuning_gt_fifteen i)

theorem finiteLiftExteriorAntiDiagonal_positive (S : Finset TransverseIndex) (i : Fin 7)
    (e : ℝ) (he : e ≤ ((windowRow i).upper : ℝ))
    (x : FiniteCoreRows (finiteExteriorLabels i S)) :
    let F := finiteExteriorLabels i S
    let u := finiteLiftAntiDiagonal F x
    (panelExteriorDetuning i-15)*‖u‖^2 ≤
      (inner ℂ u (finiteLiftOperator F (windowRow i) e u)).re := by
  intro F u
  let d : LiftRow × {m // m ∈ F} → ℝ :=
    fun j => transverseEnergy (windowRow i) j.2.val-e
  have hd (j : LiftRow × {m // m ∈ F}) : panelExteriorDetuning i ≤ d j := by
    have hm := (Finset.mem_sdiff.mp j.2.property).2
    have hNext : ((windowRow i).next : ℝ) ≤ transverseEnergy (windowRow i) j.2.val := by
      rw [← transverseEnergyQ_cast]
      exact_mod_cast transverseDisk_exterior_energy i j.2.val hm
    exact sub_le_sub hNext he
  have hFree : finiteLiftFree F (windowRow i) e u = WithLp.toLp 2 (fun j => (d j : ℂ)*u j) := by
    apply PiLp.ext
    rintro ⟨r,m⟩
    change finiteLiftFree F (windowRow i) e u (r,m) = (d (r,m) : ℂ)*u (r,m)
    rw [finiteLiftFree_apply,finiteLiftAntiDiagonal_swap]
    dsimp only [d]
    push_cast
    ring
  have hD := finiteDiagonal_re_inner_lower d (panelExteriorDetuning i) hd u
  rw [← hFree] at hD
  have hW : ‖finiteRowsCompress F liftPotentialOperator‖ ≤ (15 : ℝ) :=
    (finiteRowsCompress_norm_le F liftPotentialOperator).trans liftPotentialOperator_norm_lt_fifteen.le
  have hP := re_inner_ge_neg_of_norm_bound (finiteRowsCompress F liftPotentialOperator) 15 hW u
  rw [finiteLiftOperator,add_apply,inner_add_right,Complex.add_re,sub_mul]
  linarith only [hD,hP]

end PeriodicAcoustic.Class63
