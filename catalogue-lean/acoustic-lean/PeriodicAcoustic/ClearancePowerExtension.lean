import PeriodicAcoustic.AEPhysicalAxialClearanceProfile

/-! On a finite-measure adjustment set, a small-radius power estimate
extends to all positive radii by increasing the constant. -/

open MeasureTheory Set Filter UnitAddTorus
open scoped ENNReal BigOperators

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- The trivial measure bound handles radii above a fixed positive threshold. -/
theorem exists_uniform_measure_power_of_small_radii {Ω X : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (J : Set Ω) (hμ : μ J ≠ ∞) (bad : X → ℝ → Set Ω)
    (hsub : ∀ x ε, bad x ε ⊆ J) {C γ δ : ℝ} (hC : 0 < C) (hγ : 0 < γ) (hδ : 0 < δ)
    (hsmall : ∀ x ε, 0 < ε → ε < δ → μ (bad x ε) ≤ ENNReal.ofReal (C*ε^γ)) :
    ∃ D > (0 : ℝ), ∀ x ε, 0 < ε → μ (bad x ε) ≤ ENNReal.ofReal (D*ε^γ) := by
  let t := δ / 2
  have ht : 0 < t := half_pos hδ
  have htp : 0 < t^γ := Real.rpow_pos_of_pos ht γ
  let B := (μ J).toReal / t^γ
  let D := max C B
  have hCD : C ≤ D := le_max_left _ _
  have hBD : B ≤ D := le_max_right _ _
  have hB : 0 ≤ B := div_nonneg ENNReal.toReal_nonneg htp.le
  refine ⟨D,hC.trans_le hCD,fun x ε hε => ?_⟩
  by_cases hs : ε < δ
  · exact (hsmall x ε hε hs).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg hε.le γ)))
  · have hte : t ≤ ε := (half_le_self hδ.le).trans (le_of_not_gt hs)
    have htpε := Real.rpow_le_rpow ht.le hte hγ.le
    calc
      _ ≤ μ J := measure_mono (hsub x ε)
      _ = ENNReal.ofReal ((μ J).toReal) := (ENNReal.ofReal_toReal hμ).symm
      _ = ENNReal.ofReal (B * t^γ) := by rw [show B * t^γ = (μ J).toReal from div_mul_cancel₀ _ htp.ne']
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul hBD htpε htp.le (hB.trans hBD))

/-- Uniform Class 198 power law for a real periodic potential, with no
restriction on the size of the positive clearance radius. -/
theorem uniform_ae_measurable_axial_nearCollision_volume_all_radii_with_real_potential
    (j : Fin 3) {a M V₀ H : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hV₀ : 0 ≤ V₀)
    (J I : Set ℝ) (hJ : IsCompact J) (hJadm : J ⊆ Ioi (-a)) (hI : I ⊆ Iic H) :
    ∃ D γ : ℝ, 0 < D ∧ 0 < γ ∧ ∀ (A : Field) (_hA : BoundedField A)
      (V : Cell → ℝ) (hV : BoundedPotential V),
      (∀ᵐ x : Cell ∂volume, ∀ i l, A x i l = A x l i) →
      (∀ᵐ x : Cell ∂volume, ∀ ξ : Phase, a * (∑ i, ξ i^2) ≤ ∑ i, ∑ l, A x i l * (ξ i * ξ l)) →
      (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) → (∀ᵐ x : Cell ∂volume, |V x| ≤ V₀) →
      ∀ ε > 0, volume {s ∈ J | ¬ TwoPhasePotentialWindowClearance (affineField A (axialStiffnessField j) s)
        (potentialOperator V hV) 0 (axialComparisonPhase j) I ε} ≤ ENNReal.ofReal (D*ε^γ) := by
  obtain ⟨C,γ,δ,hC,hγ,hδ,hbound⟩ :=
    uniform_ae_measurable_axial_nearCollision_volume_on_admissible_compact_with_real_potential
      j ha hM hV₀ J I hJ hJadm hI
  let X := {p : Field × (Cell → ℝ) // BoundedField p.1 ∧ BoundedPotential p.2 ∧
    (∀ᵐ x : Cell ∂volume, ∀ i l, p.1 x i l = p.1 x l i) ∧
    (∀ᵐ x : Cell ∂volume, ∀ ξ : Phase, a * (∑ i, ξ i^2) ≤ ∑ i, ∑ l, p.1 x i l * (ξ i * ξ l)) ∧
    (∀ i l, ∀ᵐ x : Cell ∂volume, |p.1 x i l| ≤ M) ∧ (∀ᵐ x : Cell ∂volume, |p.2 x| ≤ V₀)}
  let bad (p : X) (ε : ℝ) := {s ∈ J | ¬ TwoPhasePotentialWindowClearance (affineField p.1.1 (axialStiffnessField j) s)
    (potentialOperator p.1.2 p.2.2.1) 0 (axialComparisonPhase j) I ε}
  have hsmall (p : X) (ε : ℝ) (hp : 0 < ε) (hε : ε < δ) : volume (bad p ε) ≤ ENNReal.ofReal (C*ε^γ) := by
    obtain ⟨⟨A,V⟩,hA,hV,hAs,hEll,hM',hV'⟩ := p
    exact hbound A hA V hV hAs hEll hM' hV' ε ⟨hp,hε⟩
  obtain ⟨D,hD,hlast⟩ := exists_uniform_measure_power_of_small_radii volume J (hJ.measure_lt_top.ne) bad
    (fun _ _ _ h => h.1) hC hγ hδ hsmall
  refine ⟨D,γ,hD,hγ,fun A hA V hV hAs hEll hM' hV' ε hε => ?_⟩
  exact hlast (⟨(A,V),hA,hV,hAs,hEll,hM',hV'⟩ : X) ε hε

end PeriodicAcoustic
