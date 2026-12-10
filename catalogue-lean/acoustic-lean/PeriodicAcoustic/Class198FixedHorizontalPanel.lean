import PeriodicAcoustic.Class198SourceCorollaries
import PeriodicAcoustic.AERationalKernelNearCollision

/-! The explicit horizontal phase pair for Class 198. -/

noncomputable section

open Set Filter MeasureTheory Matrix UnitAddTorus
open scoped ENat

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

theorem class198HorizontalProjection_posSemidef : class198HorizontalProjection.PosSemidef := by
  rw [class198HorizontalProjection, Matrix.posSemidef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num

private theorem class198_horizontal_gap_on_compact (I : Set ℝ) (_hI : IsCompact I) :
    ∃ δ > 0, ∀ E ∈ I,
      eitherSpectralGap (range (constantModeEnergy class198HorizontalProjection 0))
        (range (constantModeEnergy class198HorizontalProjection (axialComparisonPhase 0))) E δ :=
  ⟨Real.pi^2 / 2, by positivity, fun E _ => class198_horizontal_phase_uniform_gap E⟩

private theorem class198_horizontal_floor_at_minus_half
    (A : Field) {a : ℝ} (ha : 0 < a)
    (hA : ∀ᵐ x : Cell ∂volume, ∀ v : Phase,
      a * (∑ i, v i^2) ≤ ∑ i, ∑ j, A x i j * (v i*v j)) :
    ∀ᵐ x : Cell ∂volume, ∀ v : Phase,
      (a/2) * (∑ i, v i^2) ≤
        ∑ i, ∑ j, affineField A
          (constantIncrementField class198HorizontalProjection class198HorizontalProjection_posSemidef)
          (-a/2) x i j * (v i*v j) := by
  filter_upwards [hA] with x hx v
  have hQ : ∑ i, ∑ j, class198HorizontalProjection i j * (v i*v j) = v 0^2+v 1^2 := by
    simp [class198HorizontalProjection, Fin.sum_univ_three, pow_two]
  have hshift : ∑ i, ∑ j, affineField A
      (constantIncrementField class198HorizontalProjection class198HorizontalProjection_posSemidef)
      (-a/2) x i j * (v i*v j) =
      (∑ i, ∑ j, A x i j * (v i*v j)) + (-a/2) * (v 0^2+v 1^2) := by
    unfold affineField
    simp only [constantIncrementField, constantTensor_field, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum, hQ]
  rw [hshift]
  have hb : v 0^2+v 1^2 ≤ ∑ i, v i^2 := by
    rw [Fin.sum_univ_three]
    linarith only [sq_nonneg (v 2)]
  nlinarith only [hx v, mul_le_mul_of_nonneg_left hb ha.le]

/-- For horizontal adjustments, the fixed phases zero and the marked
half-shift give both the uniform count and the finite-list clearance. -/
theorem class198_horizontal_uniform_count_and_clearance
    {a M V₀ H : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hV₀ : 0 ≤ V₀)
    (J I : Set ℝ) (hJ : IsCompact J) (hJt : J ⊆ Ioi (-a/2)) (hI : I ⊆ Iic H) :
    let P := constantIncrementField class198HorizontalProjection class198HorizontalProjection_posSemidef
    ∃ N : ℕ, (∀ (A : Field) (_hA : BoundedField A) (V : Cell → ℝ) (hV : BoundedPotential V),
      (∀ᵐ x : Cell ∂volume, ∀ i j, A x i j = A x j i) →
      (∀ᵐ x : Cell ∂volume, ∀ v : Phase,
        a * (∑ i, v i^2) ≤ ∑ i, ∑ j, A x i j * (v i*v j)) →
      (∀ i j, ∀ᵐ x : Cell ∂volume, |A x i j| ≤ M) →
      (∀ᵐ x : Cell ∂volume, |V x| ≤ V₀) →
      {s ∈ J | ∃ E ∈ I,
        PresentWithPotential (affineField A P s) (potentialOperator V hV) 0 E ∧
        PresentWithPotential (affineField A P s) (potentialOperator V hV) (axialComparisonPhase 0) E
      }.encard ≤ N) ∧
      ∀ F : Finset ℝ, (↑F : Set ℝ) ⊆ J → N < F.card →
        ∃ ε > 0, ∀ (A : Field) (_hA : BoundedField A) (V : Cell → ℝ) (hV : BoundedPotential V),
          (∀ᵐ x : Cell ∂volume, ∀ i j, A x i j = A x j i) →
          (∀ᵐ x : Cell ∂volume, ∀ v : Phase,
            a * (∑ i, v i^2) ≤ ∑ i, ∑ j, A x i j * (v i*v j)) →
          (∀ i j, ∀ᵐ x : Cell ∂volume, |A x i j| ≤ M) →
          (∀ᵐ x : Cell ∂volume, |V x| ≤ V₀) →
          ∃ s ∈ F, TwoPhasePotentialWindowClearance (affineField A P s) (potentialOperator V hV)
            0 (axialComparisonPhase 0) I ε := by
  obtain ⟨N,hCount,hClear⟩ := uniform_ae_constant_count_and_clearance_on_admissible_compact_of_gap
    class198HorizontalProjection class198HorizontalProjection_posSemidef 0 (axialComparisonPhase 0)
    class198_horizontal_gap_on_compact (half_pos ha) hM hV₀ J I hJ hJt hI
  refine ⟨N, ?_, ?_⟩
  · intro A hA V hV hSym hEll hABound hVBound
    exact hCount A hA (potentialOperator V hV) hSym (class198_horizontal_floor_at_minus_half A ha hEll)
      hABound (potentialOperator_isSelfAdjoint V hV)
      (potentialOperator_norm_le_of_ae_bound V hV hV₀ hVBound)
  · intro F hF hN
    obtain ⟨ε,hε,hClear⟩ := hClear F hF hN
    refine ⟨ε,hε,fun A hA V hV hSym hEll hABound hVBound => ?_⟩
    exact hClear A hA (potentialOperator V hV) hSym (class198_horizontal_floor_at_minus_half A ha hEll)
      hABound (potentialOperator_isSelfAdjoint V hV)
      (potentialOperator_norm_le_of_ae_bound V hV hV₀ hVBound)

end PeriodicAcoustic
