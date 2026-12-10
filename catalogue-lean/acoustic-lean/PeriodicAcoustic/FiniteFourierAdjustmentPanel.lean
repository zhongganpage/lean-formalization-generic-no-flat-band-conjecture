import PeriodicAcoustic.UniformAffineCollisions
import PeriodicAcoustic.FiniteFourierArrays

/-! Finite-Fourier families satisfy the multiplier continuity hypothesis
of the uniform collision theorem, with the same prescribed support. -/

noncomputable section

open Set
open scoped ENat

namespace PeriodicAcoustic.FourierArrayFamily

attribute [local instance] circleHaarMeasureSpace

/-- On a compact collection of prescribed Fourier arrays, all sufficiently
large lists of constant axial adjustments have uniform positive spectral
clearance in the specified energy window. -/
theorem uniform_axial_adjustments {ι : Type*} [Fintype ι] (F : FourierArrayFamily ι)
    (j : Fin 3) (K : Set (ι → ℝ)) (hK : IsCompact K) (J I : Set ℝ)
    (hJ : IsCompact J) (hI : IsCompact I)
    (hell : ∀ v ∈ K, J ⊆ axialAdjustmentDomain (F.tensor v).field j) :
    ∃ N : ℕ, (∀ v ∈ K, {s ∈ J | ∃ E ∈ I,
      Present (affineField (F.tensor v).field (axialStiffnessField j) s) 0 E ∧
      Present (affineField (F.tensor v).field (axialStiffnessField j) s) (axialComparisonPhase j) E}.encard ≤ N) ∧
      ∀ L : Finset ℝ, (↑L : Set ℝ) ⊆ J → N < L.card → ∃ r > 0, ∀ v ∈ K, ∃ s ∈ L,
        TwoPhaseWindowClearance (affineField (F.tensor v).field (axialStiffnessField j) s)
          0 (axialComparisonPhase j) I r := by
  let C := (constantTensor F.background F.backgroundSymmetric).field
  let B (i : ι) := (F.basisTensor i).field
  have hC : C = fun _ => F.background := by
    funext x i l
    exact constantTensor_field _ _ _ _ _
  have hF (v : ι → ℝ) : (F.tensor v).field = coefficientField C B v := by
    rw [F.tensor_field,hC]
  apply uniform_axial_collision_count_and_clearance (fun v => (F.tensor v).field)
    (fun v => (F.tensor v).boundedField) (fun v => (F.tensor v).field_symmetric) _ j K hK J I hJ hI hell
  intro i l
  convert continuous_coefficientField_entry C B (constantTensor F.background F.backgroundSymmetric).boundedField
    (fun n => (F.basisTensor n).boundedField) i l using 1
  funext v
  simp only [hF]

end PeriodicAcoustic.FourierArrayFamily
