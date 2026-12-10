import PeriodicAcoustic.Class63FiniteWeightGraph
import PeriodicAcoustic.Class63FiniteRowsCompression

/-! Compatibility of the literal four-row graph normalization with
finite Fourier section coordinates. -/

noncomputable section

open scoped InnerProductSpace

namespace PeriodicAcoustic.Class63

open Class59

abbrev FiniteCoreRows (S : Finset TransverseIndex) := SectionCoordinates (Fin 4) S

def finiteCoreKinetic (S : Finset TransverseIndex) (i : Fin 7) (e : ℝ) :
    FiniteCoreRows S →L[ℂ] FiniteCoreRows S :=
  finiteRowsDiagonal S (fun m => (coreKineticParameter i e m : ℂ))

def finiteCenteredCore (S : Finset TransverseIndex) (i : Fin 7) (e : ℝ) :
    FiniteCoreRows S →L[ℂ] FiniteCoreRows S :=
  finiteCoreKinetic S i e+finiteRowsCompress S literalCenteredMaterial

theorem coreWeightInverse_finiteRowsInsert (S : Finset TransverseIndex) (i : Fin 7) (e : ℝ)
    (x : FiniteCoreRows S) :
    coreWeightInverse i e (finiteRowsInsert S x) =
      finiteRowsInsert S (finiteRowsWeightEquiv S (coreKineticParameter i e) x) := by
  apply PiLp.ext
  intro r
  apply lp.ext
  funext m
  change coreWeightInverse i e (finiteRowsInsertValue S x) r m =
    finiteRowsInsertValue S (finiteRowsWeightEquiv S (coreKineticParameter i e) x) r m
  rw [coreWeightInverse,coreDiagonal_apply,finiteRowsInsertValue_apply,finiteRowsInsertValue_apply]
  by_cases hm : m ∈ S
  · rw [dite_eq_left hm,dite_eq_left hm,finiteRowsWeightEquiv,finiteRowsDiagonalEquiv_apply]
    rw [coreInverseWeight,Complex.ofReal_inv]
  · rw [dite_eq_right hm,dite_eq_right hm,mul_zero]

theorem finiteRowsCompress_literalPreconditionedCore (S : Finset TransverseIndex)
    (i : Fin 7) (e : ℝ) (x : FiniteCoreRows S) :
    finiteRowsCompress S (literalPreconditionedCore i e) x =
      finiteCenteredCore S i e (finiteRowsWeightEquiv S (coreKineticParameter i e) x) := by
  apply PiLp.ext
  intro j
  rw [finiteRowsCompress_apply]
  let y := finiteRowsInsert S x
  let z := finiteRowsWeightEquiv S (coreKineticParameter i e) x
  change literalPreconditionedCore i e y j.1 j.2.val =
    (finiteCenteredCore S i e z) j
  have hY : coreWeightInverse i e y = finiteRowsInsert S z :=
    coreWeightInverse_finiteRowsInsert S i e x
  rw [literalPreconditionedCore,preconditionedCore,finiteCenteredCore,add_apply,
    add_apply,PiLp.add_apply,PiLp.add_apply,lp.coeFn_add,Pi.add_apply,
    coreWeightedKinetic_apply,ContinuousLinearMap.comp_apply,hY,finiteCoreKinetic,
    finiteRowsDiagonal_apply,finiteRowsCompress_apply]
  change (coreKineticParameter i e j.2.val : ℂ)*finiteRowsInsertValue S z j.1 j.2.val +
      literalCenteredMaterial (finiteRowsInsert S z) j.1 j.2.val =
    (coreKineticParameter i e j.2.val : ℂ)*z j +
      literalCenteredMaterial (finiteRowsInsert S z) j.1 j.2.val
  rw [finiteRowsInsertValue_apply,dite_eq_left j.2.property]

end PeriodicAcoustic.Class63
