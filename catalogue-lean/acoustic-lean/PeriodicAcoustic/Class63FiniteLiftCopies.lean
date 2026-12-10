import PeriodicAcoustic.Class63FiniteLiteralLift
import PeriodicAcoustic.Class63FiniteCoreNormalization
import PeriodicAcoustic.Class63LiftBlockOperators

/-! The two four-row copies of a finite lift, with exact inner products
and compatible insertion into the full Fourier lattice. -/

noncomputable section

open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class63

open Class59

def finiteLiftCopy (S : Finset TransverseIndex) (x : FiniteLiftRows S) (b : Bool) :
    FiniteCoreRows S :=
  WithLp.toLp 2 fun j => x ((b,j.1),j.2)

theorem finiteLiftCopy_apply (S : Finset TransverseIndex) (x : FiniteLiftRows S)
    (b : Bool) (j : Fin 4 × {m // m ∈ S}) :
    finiteLiftCopy S x b j = x ((b,j.1),j.2) := rfl

def finiteLiftJoinCopies (S : Finset TransverseIndex) (x : FiniteCoreRows S × FiniteCoreRows S) :
    FiniteLiftRows S :=
  WithLp.toLp 2 fun j => if j.1.1 then x.2 (j.1.2,j.2) else x.1 (j.1.2,j.2)

theorem finiteLiftJoinCopies_false (S : Finset TransverseIndex)
    (x : FiniteCoreRows S × FiniteCoreRows S) (j : Fin 4 × {m // m ∈ S}) :
    finiteLiftJoinCopies S x ((false,j.1),j.2) = x.1 j := rfl

theorem finiteLiftJoinCopies_true (S : Finset TransverseIndex)
    (x : FiniteCoreRows S × FiniteCoreRows S) (j : Fin 4 × {m // m ∈ S}) :
    finiteLiftJoinCopies S x ((true,j.1),j.2) = x.2 j := rfl

def finiteLiftCopyEquiv (S : Finset TransverseIndex) :
    FiniteLiftRows S ≃ₗ[ℂ] FiniteCoreRows S × FiniteCoreRows S where
  toFun x := (finiteLiftCopy S x false,finiteLiftCopy S x true)
  invFun := finiteLiftJoinCopies S
  left_inv x := by
    apply PiLp.ext
    rintro ⟨⟨b,r⟩,m⟩
    cases b <;> rfl
  right_inv x := by
    apply Prod.ext
    · apply PiLp.ext
      intro j
      rw [finiteLiftCopy_apply,finiteLiftJoinCopies_false]
    · apply PiLp.ext
      intro j
      rw [finiteLiftCopy_apply,finiteLiftJoinCopies_true]
  map_add' x y := by
    apply Prod.ext <;> apply PiLp.ext <;> intro j <;> rfl
  map_smul' c x := by
    apply Prod.ext <;> apply PiLp.ext <;> intro j <;> rfl

theorem finiteLiftCopy_inner (S : Finset TransverseIndex) (x y : FiniteLiftRows S) :
    inner ℂ x y = inner ℂ (finiteLiftCopy S x false) (finiteLiftCopy S y false) +
      inner ℂ (finiteLiftCopy S x true) (finiteLiftCopy S y true) := by
  simp only [PiLp.inner_apply,Fintype.sum_prod_type,Fintype.sum_bool,finiteLiftCopy_apply]
  ac_rfl

theorem finiteLiftCopy_norm_sq_add (S : Finset TransverseIndex) (x : FiniteLiftRows S) :
    ‖x‖^2 = ‖finiteLiftCopy S x false‖^2 + ‖finiteLiftCopy S x true‖^2 := by
  simp only [PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type,Fintype.sum_bool,finiteLiftCopy_apply]
  ac_rfl

theorem liftCopy_finiteRowsInsert (S : Finset TransverseIndex) (x : FiniteLiftRows S)
    (b : Bool) :
    liftCopy (finiteRowsInsert S x) b = finiteRowsInsert S (finiteLiftCopy S x b) := by
  apply PiLp.ext
  intro r
  apply lp.ext
  funext m
  change finiteRowsInsertValue S x (b,r) m =
    finiteRowsInsertValue S (finiteLiftCopy S x b) r m
  rw [finiteRowsInsertValue_apply,finiteRowsInsertValue_apply]
  by_cases hm : m ∈ S
  · rw [dite_eq_left hm,dite_eq_left hm,finiteLiftCopy_apply]
  · rw [dite_eq_right hm,dite_eq_right hm]

end PeriodicAcoustic.Class63
