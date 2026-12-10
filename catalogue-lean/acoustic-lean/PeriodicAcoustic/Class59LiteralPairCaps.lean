import PeriodicAcoustic.Class59RetainedStencilData
import PeriodicAcoustic.Class59ReflectedPairSchur
import PeriodicAcoustic.Class59Arithmetic

/-! Kernel-checked row and column majorants of the actual two-direction
Fourier coefficients on each reflected axial pair. -/

open scoped BigOperators

namespace PeriodicAcoustic.Class59

/-- The sum of absolute rational coordinates bounds the norm of the
corresponding complex coefficient. -/
def gaussianCoefficientAbsBound (z : GaussianRat) : ℚ := |z.re|+|z.im|

theorem gaussianCoefficient_norm_le_absBound (z : GaussianRat) :
    ‖z.toComplex‖ ≤ (gaussianCoefficientAbsBound z : ℝ) := by
  have h := Complex.norm_le_abs_re_add_abs_im z.toComplex
  simpa only [GaussianRat.toComplex_eq, gaussianCoefficientAbsBound, Rat.cast_add, Rat.cast_abs] using h

/-- The bound includes both actual consolidated Fourier coefficients at
the two directions of the same hop. -/
def literalDirectionalPairEntryCap (k : Fin 5) (r c : RetainedRow) : ℚ :=
  gaussianCoefficientAbsBound (retainedSignedCoefficient (resonantShift k) r c) +
    gaussianCoefficientAbsBound (retainedSignedCoefficient (-resonantShift k) r c)

set_option maxHeartbeats 2000000 in
/-- Exact finite checks for all five source matrices J and all reflected
2×2 blocks, in both row and column order. -/
theorem literalDirectionalPair_rowColumn_certificate : ∀ (k : Fin 5) (i j : Fin 4),
    (∀ s : Bool, (∑ t : Bool, literalDirectionalPairEntryCap k (i,s) (j,t)) ≤ J k i j) ∧
      (∀ t : Bool, (∑ s : Bool, literalDirectionalPairEntryCap k (i,s) (j,t)) ≤ J k i j) := by
  intro k i
  fin_cases k <;> fin_cases i <;> decide +kernel

/-- A physical directional block with the literal forward and reverse
coefficients satisfies the reflected-pair Schur input for its J matrix. -/
theorem reflectedPairCap_of_retainedFourierEntries (k : Fin 5)
    (A : ReflectedFiber (Fin 4) →L[ℂ] ReflectedFiber (Fin 4))
    (hForward : ∀ r c, reflectedEntry A r c =
      (retainedSignedCoefficient (resonantShift k) r c).toComplex)
    (hReverse : ∀ r c, reflectedEntry A.adjoint r c =
      (retainedSignedCoefficient (-resonantShift k) r c).toComplex) :
    ReflectedPairCap A (fun i j => (J k i j : ℝ)) := by
  have hEntry (i j : Fin 4) (s t : Bool) :
      reflectedEntryCap A i j s t ≤ (literalDirectionalPairEntryCap k (i,s) (j,t) : ℝ) := by
    rw [reflectedEntryCap, hForward, hReverse, literalDirectionalPairEntryCap, Rat.cast_add]
    exact add_le_add (gaussianCoefficient_norm_le_absBound _) (gaussianCoefficient_norm_le_absBound _)
  intro i j
  obtain ⟨hRows,hCols⟩ := literalDirectionalPair_rowColumn_certificate k i j
  constructor
  · intro s
    apply (Finset.sum_le_sum (fun t _ => hEntry i j s t)).trans
    rw [← Rat.cast_sum]
    change ((∑ t : Bool, literalDirectionalPairEntryCap k (i,s) (j,t) : ℚ) : ℝ) ≤ (J k i j : ℝ)
    exact_mod_cast hRows s
  · intro t
    apply (Finset.sum_le_sum (fun s _ => hEntry i j s t)).trans
    rw [← Rat.cast_sum]
    change ((∑ s : Bool, literalDirectionalPairEntryCap k (i,s) (j,t) : ℚ) : ℝ) ≤ (J k i j : ℝ)
    exact_mod_cast hCols t

end PeriodicAcoustic.Class59
