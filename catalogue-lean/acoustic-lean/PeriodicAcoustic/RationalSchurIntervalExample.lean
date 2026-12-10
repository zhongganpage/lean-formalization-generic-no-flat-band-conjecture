import PeriodicAcoustic.RationalSchurInterval
import PeriodicAcoustic.RationalSchurPointExample

/-! A rational closed-interval certificate for the transverse cosine tensor. -/

open Set
open scoped Matrix

namespace PeriodicAcoustic.RationalSchurPointExample

private def slopeWitness : GaussianGramWitness retained where
  bound := 1
  factor := ⟨1, 1, fun _ => 0⟩

/-- Use the point certificate's zero residual bounds at both endpoints and
its effective lower bound at the midpoint. The normalized slope has norm one. -/
def intervalWitness : RationalTrigTensor.SchurIntervalWitness retained where
  cubeRadius := witness.cubeRadius
  phaseBound := witness.phaseBound
  leftLo := witness.left
  leftHi := witness.left
  rightLo := witness.right
  rightHi := witness.right
  midpoint := witness.effective
  slope := slopeWitness

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2200000 in
/-- The nonconstant transverse cosine tensor has no flat band for any
physical energy in the normalized closed interval `[2/5, 3/5]`. -/
theorem noFlatOn_closed_interval :
    NoFlatOn tensor.toTrig.field
      (Icc (fourierEnergyUnit * (2 / 5)) (fourierEnergyUnit * (3 / 5))) := by
  have h := tensor.noFlatOn_of_schurIntervalWitness zeroPhase (4 / 5) (6 / 5)
    (2 / 5) (3 / 5) trial intervalWitness (by simp) (by norm_num)
    tensor_elliptic tensor_upper
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

end PeriodicAcoustic.RationalSchurPointExample
