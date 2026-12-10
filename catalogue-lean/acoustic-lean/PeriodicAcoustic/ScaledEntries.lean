import PeriodicAcoustic.MatrixElement

/-! Dimensionless Fourier matrix elements. Energies in this module are in
units of 4π², and phases are in units of 2π. -/

noncomputable section

open scoped BigOperators

namespace PeriodicAcoustic

/-- Convert a dimensionless phase to the phase of the physical weak fibre. -/
def physicalPhase (q : Phase) : Phase := fun j => (2 * Real.pi) * q j

/-- Integer mode plus dimensionless phase, with no factor of 2π. -/
def normalizedMomentum (q : Phase) (n : Index) (i : Fin 3) : ℝ := (n i : ℝ) + q i

/-- Fourier matrix element divided by 4π². -/
def TrigTensor.normalizedEntry (A : TrigTensor) (q : Phase) (m n : Index) : ℂ :=
  ∑ i, ∑ j, (normalizedMomentum q m i : ℂ) * A.coefficient (m - n) i j *
    (normalizedMomentum q n j : ℂ)

/-- Each complete residual column, with target Fourier mode n. -/
def TrigTensor.residual (A : TrigTensor) (q : Phase) (s : ℝ) (F : Finset Index)
    (U : Index → Index → ℂ) (m n : Index) : ℂ :=
  (∑ j ∈ F, (A.normalizedEntry q m j - (if m = j then (s : ℂ) else 0)) * U j n) -
    (if m = n then 1 else 0)

theorem momentum_physicalPhase (q : Phase) (n : Index) (i : Fin 3) :
    momentum (physicalPhase q) n i = (2 * Real.pi) * normalizedMomentum q n i := by
  unfold momentum physicalPhase normalizedMomentum
  ring

theorem TrigTensor.physical_entry_eq_scaled (A : TrigTensor) (q : Phase)
    (m n : Index) :
    (∑ i, ∑ j, (momentum (physicalPhase q) m i : ℂ) * A.coefficient (m - n) i j *
      (momentum (physicalPhase q) n j : ℂ)) =
      ((4 * Real.pi ^ 2 : ℝ) : ℂ) * A.normalizedEntry q m n := by
  unfold TrigTensor.normalizedEntry
  simp only [momentum_physicalPhase, Complex.ofReal_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    push_cast
    ring

end PeriodicAcoustic
