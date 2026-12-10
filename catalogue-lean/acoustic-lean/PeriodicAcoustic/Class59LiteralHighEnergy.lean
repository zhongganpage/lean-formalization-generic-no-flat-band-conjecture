import PeriodicAcoustic.Class59HighEnergyNoFlat
import PeriodicAcoustic.Class59FinitePhysicalSignedLower

/-! Literal high-energy exclusion for the Class 49 acoustic tensor
by the Class 59 resonant-component comparison. -/

noncomputable section

open Set

namespace PeriodicAcoustic.Class59

theorem normalizedPencil_injective_above_cutoff (e : ℝ) (β : TransversePhase)
    (he : (comparisonCutoff : ℝ) ≤ e) : Function.Injective (normalizedPencil e β) :=
  normalizedPencil_injective_of_finite_signedLower e β he
    (finiteSignedLower_of_finiteReflectedAxialRows e β 4 _ (finiteReflectedSignedLower e β))

/-- The physical energy interval includes the exact cutoff. -/
theorem noFlatOn_highEnergy :
    NoFlatOn Class49.tensor.field (Ici (2233052*Real.pi^2)) :=
  noFlatOn_highEnergy_of_reflectedSignedLower finiteReflectedSignedLower

end PeriodicAcoustic.Class59
