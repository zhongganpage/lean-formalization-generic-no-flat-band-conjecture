import PeriodicAcoustic.Class63FiniteLiftCopies
import PeriodicAcoustic.Class63LiftExactBlocks

/-! Each finite lifted row is the literal centered row or its adjoint
with a single compressed full-lattice boundary Gram. -/

noncomputable section

open scoped InnerProductSpace BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class63

open Class59

theorem finiteRowsCompress_adjoint {A : Type*} [DecidableEq A]
    {R : Type*} [Fintype R] (S : Finset A) (P : SectionRows R A →L[ℂ] SectionRows R A) :
    (finiteRowsCompress S P).adjoint = finiteRowsCompress S P.adjoint := by
  simp only [finiteRowsCompress,finiteRowsSection,ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint,ContinuousLinearMap.comp_assoc]

theorem finiteCoreKinetic_adjoint (S : Finset TransverseIndex) (i : Fin 7) (e : ℝ) :
    (finiteCoreKinetic S i e).adjoint = finiteCoreKinetic S i e := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  simp only [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp only [finiteCoreKinetic,finiteRowsDiagonal_apply,RCLike.inner_apply,map_mul,
    Complex.conj_ofReal]
  ring

theorem finiteLiftCopy_compressPotential (S : Finset TransverseIndex)
    (x : FiniteLiftRows S) (b : Bool) :
    finiteLiftCopy S (finiteRowsCompress S liftPotentialOperator x) b =
      finiteRowsSection S (liftCopy (liftPotentialOperator (finiteRowsInsert S x)) b) := by
  rw [finiteRowsCompress_apply,finiteRowsSection_eq_restrict]
  rfl

theorem finiteLiftCopy_free_false (S : Finset TransverseIndex) (i : Fin 7) (e : ℝ)
    (x : FiniteLiftRows S) :
    finiteLiftCopy S (finiteLiftFree S (windowRow i) e x) false =
      -finiteCoreKinetic S i e (finiteLiftCopy S x true) := by
  apply PiLp.ext
  intro j
  simp only [finiteLiftCopy_apply,finiteLiftFree_apply,finiteCoreKinetic,PiLp.neg_apply,
    finiteRowsDiagonal_apply,coreKineticParameter]
  change ((e-transverseEnergy (windowRow i) j.2.val : ℝ) : ℂ) * x ((true,j.1),j.2) =
    -(((transverseEnergy (windowRow i) j.2.val-e : ℝ) : ℂ) * x ((true,j.1),j.2))
  push_cast
  ring

theorem finiteLiftCopy_free_true (S : Finset TransverseIndex) (i : Fin 7) (e : ℝ)
    (x : FiniteLiftRows S) :
    finiteLiftCopy S (finiteLiftFree S (windowRow i) e x) true =
      -finiteCoreKinetic S i e (finiteLiftCopy S x false) := by
  apply PiLp.ext
  intro j
  simp only [finiteLiftCopy_apply,finiteLiftFree_apply,finiteCoreKinetic,PiLp.neg_apply,
    finiteRowsDiagonal_apply,coreKineticParameter]
  change ((e-transverseEnergy (windowRow i) j.2.val : ℝ) : ℂ) * x ((false,j.1),j.2) =
    -(((transverseEnergy (windowRow i) j.2.val-e : ℝ) : ℂ) * x ((false,j.1),j.2))
  push_cast
  ring

theorem finiteLiftCopy_add (S : Finset TransverseIndex) (x y : FiniteLiftRows S) (b : Bool) :
    finiteLiftCopy S (x+y) b = finiteLiftCopy S x b+finiteLiftCopy S y b := by
  apply PiLp.ext
  intro j
  rfl

theorem finiteLiftCopy_operator_false (S : Finset TransverseIndex) (i : Fin 7) (e : ℝ)
    (x : FiniteLiftRows S) :
    finiteLiftCopy S (finiteLiftOperator S (windowRow i) e x) false =
      (-1/2 : ℂ) • finiteRowsCompress S (literalRightOperator.adjoint.comp literalRightOperator)
        (finiteLiftCopy S x false) -
        (finiteCenteredCore S i e).adjoint (finiteLiftCopy S x true) := by
  rw [finiteLiftOperator,add_apply,finiteLiftCopy_add,finiteLiftCopy_free_false,
    finiteLiftCopy_compressPotential,liftPotentialOperator_false,liftCopy_finiteRowsInsert,
    liftCopy_finiteRowsInsert,map_sub,map_smul,finiteCenteredCore,map_add,
    finiteCoreKinetic_adjoint,finiteRowsCompress_adjoint,add_apply]
  change -finiteCoreKinetic S i e (finiteLiftCopy S x true) +
      ((-1/2 : ℂ) • finiteRowsCompress S (literalRightOperator.adjoint.comp literalRightOperator)
        (finiteLiftCopy S x false) -
        finiteRowsCompress S literalCenteredMaterial.adjoint (finiteLiftCopy S x true)) = _
  abel

theorem finiteLiftCopy_operator_true (S : Finset TransverseIndex) (i : Fin 7) (e : ℝ)
    (x : FiniteLiftRows S) :
    finiteLiftCopy S (finiteLiftOperator S (windowRow i) e x) true =
      -finiteCenteredCore S i e (finiteLiftCopy S x false) +
      (-1/2 : ℂ) • finiteRowsCompress S (literalLeftOperator.comp literalLeftOperator.adjoint)
        (finiteLiftCopy S x true) := by
  rw [finiteLiftOperator,add_apply,finiteLiftCopy_add,finiteLiftCopy_free_true,
    finiteLiftCopy_compressPotential,liftPotentialOperator_true,liftCopy_finiteRowsInsert,
    liftCopy_finiteRowsInsert,map_add,map_neg,map_smul,finiteCenteredCore,add_apply]
  change -finiteCoreKinetic S i e (finiteLiftCopy S x false) +
      (-finiteRowsCompress S literalCenteredMaterial (finiteLiftCopy S x false)+
        (-1/2 : ℂ) • finiteRowsCompress S (literalLeftOperator.comp literalLeftOperator.adjoint)
          (finiteLiftCopy S x true)) = _
  abel

end PeriodicAcoustic.Class63
