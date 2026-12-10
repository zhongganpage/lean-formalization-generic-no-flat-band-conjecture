import PeriodicAcoustic.Class63RowPhysicalGain
import PeriodicAcoustic.Class63FiniteCoreNormalization

/-! The finite centered core and its graph normalization at an arbitrary
source transverse phase. -/

noncomputable section

namespace PeriodicAcoustic.Class63

open Class59

def finiteCoreKineticForRow (S : Finset TransverseIndex) (r : WindowRow) (e : ℝ) :
    FiniteCoreRows S →L[ℂ] FiniteCoreRows S :=
  finiteRowsDiagonal S (fun m => (coreDetuningForRow r e m : ℂ))

def finiteCenteredCoreForRow (S : Finset TransverseIndex) (r : WindowRow) (e : ℝ) :
    FiniteCoreRows S →L[ℂ] FiniteCoreRows S :=
  finiteCoreKineticForRow S r e+finiteRowsCompress S literalCenteredMaterial

theorem coreWeightInverseForRow_finiteRowsInsert (S : Finset TransverseIndex) (r : WindowRow) (e : ℝ)
    (x : FiniteCoreRows S) :
    coreWeightInverseForRow r e (finiteRowsInsert S x) =
      finiteRowsInsert S (finiteRowsWeightEquiv S (coreDetuningForRow r e) x) := by
  apply PiLp.ext
  intro j
  apply lp.ext
  funext m
  change coreWeightInverseForRow r e (finiteRowsInsertValue S x) j m =
    finiteRowsInsertValue S (finiteRowsWeightEquiv S (coreDetuningForRow r e) x) j m
  rw [coreWeightInverseForRow,coreDiagonal_apply,finiteRowsInsertValue_apply,finiteRowsInsertValue_apply]
  by_cases hm : m ∈ S
  · rw [dite_eq_left hm,dite_eq_left hm,finiteRowsWeightEquiv,finiteRowsDiagonalEquiv_apply]
    rw [coreInverseWeight,Complex.ofReal_inv]
  · rw [dite_eq_right hm,dite_eq_right hm,mul_zero]

theorem finiteRowsCompress_literalPreconditionedCoreForRow (S : Finset TransverseIndex)
    (r : WindowRow) (e : ℝ) (x : FiniteCoreRows S) :
    finiteRowsCompress S (literalPreconditionedCoreForRow r e) x =
      finiteCenteredCoreForRow S r e (finiteRowsWeightEquiv S (coreDetuningForRow r e) x) := by
  apply PiLp.ext
  intro j
  rw [finiteRowsCompress_apply]
  let y := finiteRowsInsert S x
  let z := finiteRowsWeightEquiv S (coreDetuningForRow r e) x
  change literalPreconditionedCoreForRow r e y j.1 j.2.val = finiteCenteredCoreForRow S r e z j
  have hY : coreWeightInverseForRow r e y = finiteRowsInsert S z :=
    coreWeightInverseForRow_finiteRowsInsert S r e x
  rw [literalPreconditionedCoreForRow,preconditionedCoreForRow,finiteCenteredCoreForRow,add_apply,
    add_apply,PiLp.add_apply,PiLp.add_apply,lp.coeFn_add,Pi.add_apply,
    coreWeightedKineticForRow_apply,ContinuousLinearMap.comp_apply,hY,finiteCoreKineticForRow,
    finiteRowsDiagonal_apply,finiteRowsCompress_apply]
  change (coreDetuningForRow r e j.2.val : ℂ)*finiteRowsInsertValue S z j.1 j.2.val +
      literalCenteredMaterial (finiteRowsInsert S z) j.1 j.2.val =
    (coreDetuningForRow r e j.2.val : ℂ)*z j +
      literalCenteredMaterial (finiteRowsInsert S z) j.1 j.2.val
  rw [finiteRowsInsertValue_apply,dite_eq_left j.2.property]

end PeriodicAcoustic.Class63
