import PeriodicAcoustic.Class63LiteralStencilOperators
import PeriodicAcoustic.Class63LiftFourierCompression

/-! The eight-row lift and the four-row physical operators use the
same finite stencil actions. -/

noncomputable section

open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class63

open Class56 Class59

theorem blockRowOperator_adjoint {α β : Type*} [Fintype α] [Fintype β]
    (A : α → β → TransverseBlockL2 ℂ →L[ℂ] TransverseBlockL2 ℂ) :
    (blockRowOperator A).adjoint = blockRowOperator (fun j i => (A i j).adjoint) := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro v u
  simp only [PiLp.inner_apply,blockRowOperator_apply,sum_inner,inner_sum,ContinuousLinearMap.adjoint_inner_left]
  exact Finset.sum_comm

private theorem stencilUnitShift_adjoint (q : TransverseIndex) :
    (stencilUnitShift q).adjoint = stencilUnitShift (-q) := by
  apply ContinuousLinearMap.ext
  intro u
  apply lp.ext
  funext m
  change (stencilUnitShift q).adjoint u m = stencilUnitShift (-q) u m
  simp [stencilUnitShift,transverseBlockShift_adjoint_apply,sub_neg_eq_add,ContinuousLinearMap.adjoint_one]

theorem transverseStencilOperator_adjoint (L : TransverseStencil) :
    (transverseStencilOperator L).adjoint = transverseStencilOperator (stencilStar L) := by
  induction L with
  | nil => simp [transverseStencilOperator,stencilStar]
  | cons p L ih =>
    rw [← ContinuousLinearMap.star_eq_adjoint,transverseStencilOperator,star_add,star_smul,
      ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.star_eq_adjoint,ih,stencilUnitShift_adjoint]
    simp [stencilStar,transverseStencilOperator,GaussianRat.toComplex_star]

theorem transverseStencilAction_sum_coefficients
    (L : TransverseStencil) (F : Finset TransverseIndex)
    (h : ∀ p ∈ L, p.1 ∈ F) (u : TransverseIndex → ℂ) (m : TransverseIndex) :
    transverseStencilAction L u m = ∑ q ∈ F, (stencilCoefficient L q).toComplex*u (m-q) := by
  induction L with
  | nil => simp [transverseStencilAction,stencilCoefficient]
  | cons p L ih =>
    have hp : p.1 ∈ F := h p List.mem_cons_self
    have hTail : ∀ q ∈ L, q.1 ∈ F := fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hCoeff (q : TransverseIndex) : stencilCoefficient (p::L) q =
        (if p.1 = q then p.2 else 0)+stencilCoefficient L q := rfl
    change p.2.toComplex*u (m-p.1)+transverseStencilAction L u m = _
    simp only [ih hTail,hCoeff,map_add,add_mul,Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single_of_mem p.1 hp]
    · simp
    · intro q _ hq
      simp [Ne.symm hq]

theorem liftPotentialOperator_eq_blockRowOperator :
    liftPotentialOperator = blockRowOperator (fun i j => transverseStencilOperator (liftedPotentialStencil i j)) := by
  apply ContinuousLinearMap.ext
  intro u
  apply PiLp.ext
  intro i
  apply lp.ext
  funext m
  change liftPotentialOperator u i m =
    blockRowOperator (fun i j => transverseStencilOperator (liftedPotentialStencil i j)) u i m
  simp only [liftPotentialOperator_apply,blockRowOperator_apply,lp.coeFn_sum,Finset.sum_apply,
    transverseStencilOperator_apply,transverseStencilAction_sum_coefficients (liftedPotentialStencil _ _)
      liftFrequencyBox (fun p hp => liftedPotentialStencil_support _ _ p hp),liftedPotentialCoefficient]

/-- Restrict an eight-row value to one of its two four-row copies. -/
def liftCopy (u : LiftTransverseRows) (s : Bool) : CoreTransverseRows :=
  WithLp.toLp 2 (fun i => u (s,i))

theorem liftCopy_norm_sq_add (u : LiftTransverseRows) :
    ‖u‖^2 = ‖liftCopy u false‖^2+‖liftCopy u true‖^2 := by
  simp only [PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type,Fintype.sum_bool,liftCopy]
  ac_rfl

end PeriodicAcoustic.Class63
