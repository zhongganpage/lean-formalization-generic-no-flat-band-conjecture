import PeriodicAcoustic.Class59LiteralPairCaps
import PeriodicAcoustic.Class59RetainedFourierOperator
import PeriodicAcoustic.Class59PhysicalRowErrors

/-! The certified rational J bounds attached to the literal retained
physical directional blocks. -/

noncomputable section

open Matrix
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace PeriodicAcoustic.Class59

private theorem reflectedEntry_euclideanBlock (A : Matrix RetainedRow RetainedRow ℂ)
    (r c : RetainedRow) :
    reflectedEntry (Matrix.toEuclideanCLM (n := RetainedRow) (𝕜 := ℂ) A) r c = A r c := by
  classical
  rw [reflectedEntry, euclideanBlock_apply]
  simp [PiLp.single_apply, mul_ite]

/-- All five retained physical directional blocks satisfy the source
reflected-pair caps for their forward and adjoint hops. -/
theorem retainedDirectionalBlock_pairCaps : MaterialPairCaps retainedDirectionalBlock := by
  intro k
  apply reflectedPairCap_of_retainedFourierEntries k (retainedDirectionalBlock k)
  · intro r c
    rw [retainedDirectionalBlock, reflectedEntry_euclideanBlock]
    rfl
  · intro r c
    rw [retainedDirectionalBlock_adjoint, reflectedEntry_euclideanBlock]
    rfl

end PeriodicAcoustic.Class59
