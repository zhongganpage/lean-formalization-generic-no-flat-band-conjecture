import PeriodicAcoustic.Class198FixedHorizontalPanel
import PeriodicAcoustic.UniformRationalKernelNearCollision

/-! The near-collision power estimate at the fixed horizontal phase pair. -/

noncomputable section

open Set Filter MeasureTheory Matrix UnitAddTorus
open scoped ENat

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

open private class198_horizontal_gap_on_compact class198_horizontal_floor_at_minus_half
  from PeriodicAcoustic.Class198FixedHorizontalPanel

/-- The explicit horizontal phases give uniform power decay of the set of
poorly clearing adjustments throughout compact signed windows. -/
theorem class198_horizontal_nearCollision_all_radii
    {a M V₀ H : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hV₀ : 0 ≤ V₀)
    (J I : Set ℝ) (hJ : IsCompact J) (hJt : J ⊆ Ioi (-a/2)) (hI : I ⊆ Iic H) :
    let P := constantIncrementField class198HorizontalProjection class198HorizontalProjection_posSemidef
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
      ∀ (A : Field) (_hA : BoundedField A) (V : Cell → ℝ) (hV : BoundedPotential V),
        (∀ᵐ x : Cell ∂volume, ∀ i j, A x i j = A x j i) →
        (∀ᵐ x : Cell ∂volume, ∀ v : Phase,
          a * (∑ i, v i^2) ≤ ∑ i, ∑ j, A x i j * (v i*v j)) →
        (∀ i j, ∀ᵐ x : Cell ∂volume, |A x i j| ≤ M) →
        (∀ᵐ x : Cell ∂volume, |V x| ≤ V₀) →
        ∀ ε > 0, volume {s ∈ J | ¬ TwoPhasePotentialWindowClearance
          (affineField A P s) (potentialOperator V hV) 0 (axialComparisonPhase 0) I ε} ≤
          ENNReal.ofReal (C*ε^γ) := by
  let Q := class198HorizontalProjection
  let hQ := class198HorizontalProjection_posSemidef
  let P := constantIncrementField Q hQ
  let k := axialComparisonPhase 0
  obtain ⟨C,γ,δ,hC,hγ,hδ,hBound⟩ :=
    uniform_constant_nearCollision_on_admissible_compact_of_shifted Q hQ 0 k
      (fun {a' M' W₀ s₀ s₁ H'} ha' hM' hs₀ hH' =>
        (uniform_constant_potential_count_clearance_and_nearCollision_below_of_gap Q hQ 0 k
          class198_horizontal_gap_on_compact (W₀ := W₀) (s₁ := s₁) ha' hM' hs₀ hH').2)
      (half_pos ha) hM hV₀ J I hJ hJt hI
  let X := {p : Field × (Cell → ℝ) // BoundedField p.1 ∧ BoundedPotential p.2 ∧
    (∀ᵐ x : Cell ∂volume, ∀ i j, p.1 x i j = p.1 x j i) ∧
    (∀ᵐ x : Cell ∂volume, ∀ v : Phase,
      a * (∑ i, v i^2) ≤ ∑ i, ∑ j, p.1 x i j * (v i*v j)) ∧
    (∀ i j, ∀ᵐ x : Cell ∂volume, |p.1 x i j| ≤ M) ∧ (∀ᵐ x : Cell ∂volume, |p.2 x| ≤ V₀)}
  let bad (p : X) (ε : ℝ) := {s ∈ J | ¬ TwoPhasePotentialWindowClearance
    (affineField p.1.1 P s) (potentialOperator p.1.2 p.2.2.1) 0 k I ε}
  have hsmall (p : X) (ε : ℝ) (hε : 0 < ε) (hεδ : ε < δ) :
      volume (bad p ε) ≤ ENNReal.ofReal (C*ε^γ) := by
    obtain ⟨⟨A,V⟩,hA,hV,hAs,hEll,hABound,hVBound⟩ := p
    let W := potentialOperator V hV
    obtain ⟨A',hAA',hA',hA's,hA'ell,hA'bound⟩ := hA.exists_affine_symmetric_elliptic_representative
      (constantIncrementField_bounded Q hQ) (constantIncrementField_symmetric Q hQ)
      hAs (class198_horizontal_floor_at_minus_half A ha hEll) hABound
    have hsets : bad ⟨(A,V),hA,hV,hAs,hEll,hABound,hVBound⟩ ε =
        {s ∈ J | ¬ TwoPhasePotentialWindowClearance (affineField A' P s) W 0 k I ε} := by
      ext s
      have h := affineField_congr_ae hAA' (EventuallyEq.rfl (f := P)) s
      simp only [bad, mem_ofPred_eq, twoPhasePotentialWindowClearance_congr_ae h, W]
    rw [hsets]
    exact hBound A' hA' W hA's hA'ell hA'bound (potentialOperator_isSelfAdjoint V hV)
      (potentialOperator_norm_le_of_ae_bound V hV hV₀ hVBound) ε ⟨hε,hεδ⟩
  obtain ⟨D,hD,hall⟩ := exists_uniform_measure_power_of_small_radii volume J hJ.measure_ne_top bad
    (fun _ _ _ hs => hs.1) hC hγ hδ hsmall
  exact ⟨D,γ,hD,hγ,fun A hA V hV hAs hEll hABound hVBound ε hε =>
    hall (⟨(A,V),hA,hV,hAs,hEll,hABound,hVBound⟩ : X) ε hε⟩

end PeriodicAcoustic
