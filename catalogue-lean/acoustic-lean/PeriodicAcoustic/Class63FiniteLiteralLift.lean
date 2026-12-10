import PeriodicAcoustic.Class63FiniteRowsCompression
import PeriodicAcoustic.Class63LiftFourierCompression
import PeriodicAcoustic.Class63LiftExteriorInverse

/-! Exact free-plus-potential rows of the finite transverse lift. -/

noncomputable section

open scoped InnerProductSpace BigOperators

namespace PeriodicAcoustic.Class63

open Class59

abbrev FiniteLiftRows (S : Finset TransverseIndex) := SectionCoordinates LiftRow S

def finiteLiftFreeLinear (S : Finset TransverseIndex) (r : WindowRow) (e : ℝ) :
    FiniteLiftRows S →ₗ[ℂ] FiniteLiftRows S where
  toFun x := WithLp.toLp 2 fun j =>
    (((e-transverseEnergy r j.2.val : ℝ) : ℂ)) * x (exchangeLiftCopies j.1,j.2)
  map_add' x y := by
    apply PiLp.ext
    intro j
    simpa only [PiLp.add_apply] using
      (mul_add ((e-transverseEnergy r j.2.val : ℝ) : ℂ)
        (x (exchangeLiftCopies j.1,j.2)) (y (exchangeLiftCopies j.1,j.2)))
  map_smul' c x := by
    apply PiLp.ext
    intro j
    simpa only [PiLp.smul_apply,RingHom.id_apply,smul_eq_mul] using
      (mul_left_comm ((e-transverseEnergy r j.2.val : ℝ) : ℂ) c (x (exchangeLiftCopies j.1,j.2)))

def finiteLiftFree (S : Finset TransverseIndex) (r : WindowRow) (e : ℝ) :
    FiniteLiftRows S →L[ℂ] FiniteLiftRows S :=
  (finiteLiftFreeLinear S r e).toContinuousLinearMap

def finiteLiftOperator (S : Finset TransverseIndex) (r : WindowRow) (e : ℝ) :
    FiniteLiftRows S →L[ℂ] FiniteLiftRows S :=
  finiteLiftFree S r e+finiteRowsCompress S liftPotentialOperator

theorem finiteLiftFree_apply (S : Finset TransverseIndex) (r : WindowRow) (e : ℝ)
    (x : FiniteLiftRows S) (j : LiftRow × {m // m ∈ S}) :
    finiteLiftFree S r e x j = ((e-transverseEnergy r j.2.val : ℝ) : ℂ)*
      x (exchangeLiftCopies j.1,j.2) := rfl

theorem finiteLiftOperator_apply (S : Finset TransverseIndex) (r : WindowRow) (e : ℝ)
    (x : FiniteLiftRows S) (j : LiftRow × {m // m ∈ S}) :
    finiteLiftOperator S r e x j =
      ((e-transverseEnergy r j.2.val : ℝ) : ℂ)*x (exchangeLiftCopies j.1,j.2)+
      liftPotentialOperator (finiteRowsInsert S x) j.1 j.2.val := by
  rw [finiteLiftOperator,add_apply,PiLp.add_apply,finiteLiftFree_apply,finiteRowsCompress_apply]
  rfl

end PeriodicAcoustic.Class63
