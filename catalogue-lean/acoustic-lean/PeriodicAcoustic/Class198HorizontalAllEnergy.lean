import PeriodicAcoustic.Class198FixedHorizontalPanel

/-! Splicing the horizontal finite panel with a common high-energy exclusion. -/

noncomputable section

open Set MeasureTheory Matrix UnitAddTorus

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- A subfamily with a common high-energy cutoff can use the fixed
horizontal phase pair for the finite-list part of all-energy omission. -/
theorem class198_horizontal_finitePanel_allEnergy_of_highTail
    {a M V₀ H : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hV₀ : 0 ≤ V₀)
    (J : Set ℝ) (hJ : IsCompact J) (hJt : J ⊆ Ioi (-a/2)) :
    let P := constantIncrementField class198HorizontalProjection class198HorizontalProjection_posSemidef
    ∃ N : ℕ, ∀ F : Finset ℝ, (↑F : Set ℝ) ⊆ J → N < F.card →
      ∃ ε > 0, ∀ (A : Field) (_hA : BoundedField A) (V : Cell → ℝ) (hV : BoundedPotential V),
        (∀ᵐ x : Cell ∂volume, ∀ i j, A x i j = A x j i) →
        (∀ᵐ x : Cell ∂volume, ∀ v : Phase,
          a * (∑ i, v i^2) ≤ ∑ i, ∑ j, A x i j * (v i*v j)) →
        (∀ i j, ∀ᵐ x : Cell ∂volume, |A x i j| ≤ M) →
        (∀ᵐ x : Cell ∂volume, |V x| ≤ V₀) →
        (∀ s ∈ J, ∀ E > H, ∃ k : Phase, ¬ PresentWithPotential (affineField A P s)
          (potentialOperator V hV) k E) →
        ∃ s ∈ F, TwoPhasePotentialWindowClearance (affineField A P s)
          (potentialOperator V hV) 0 (axialComparisonPhase 0) (Iic H) ε ∧
          ∀ E, ∃ k : Phase, ¬ PresentWithPotential (affineField A P s)
            (potentialOperator V hV) k E := by
  obtain ⟨N,_,hClear⟩ :=
    class198_horizontal_uniform_count_and_clearance ha hM hV₀ J (Iic H) hJ hJt Subset.rfl
  refine ⟨N, fun F hF hN => ?_⟩
  obtain ⟨ε,hε,hClear⟩ := hClear F hF hN
  refine ⟨ε,hε,fun A hA V hV hSym hEll hABound hVBound hHigh => ?_⟩
  obtain ⟨s,hs,hsep⟩ := hClear A hA V hV hSym hEll hABound hVBound
  exact ⟨s,hs,hsep,potential_allEnergy_omission_of_highTail_and_clearance hε hsep (hHigh s (hF hs))⟩

/-- The horizontal adjustment changes only the constant Fourier matrix. -/
def TrigTensor.class198HorizontalAdjust (A : TrigTensor) (s : ℝ) : TrigTensor :=
  { A with
    background := fun i j => A.background i j + s * class198HorizontalProjection i j
    background_symm := fun i j => by
      rw [A.background_symm i j, real_psd_symmetric class198HorizontalProjection_posSemidef i j] }

theorem TrigTensor.class198HorizontalAdjust_field (A : TrigTensor) (s : ℝ) :
    (A.class198HorizontalAdjust s).field =
      affineField A.field
        (constantIncrementField class198HorizontalProjection class198HorizontalProjection_posSemidef) s := by
  funext x i j
  simp only [affineField, constantIncrementField, constantTensor_field]
  simp only [class198HorizontalAdjust, TrigTensor.field]
  ring

theorem TrigTensor.class198HorizontalAdjust_nonzero_coefficient (A : TrigTensor)
    (s : ℝ) (m : Index) (hm : m ≠ 0) (i j : Fin 3) :
    (A.class198HorizontalAdjust s).coefficient m i j = A.coefficient m i j := by
  simp [class198HorizontalAdjust, TrigTensor.coefficient, hm]

end PeriodicAcoustic
