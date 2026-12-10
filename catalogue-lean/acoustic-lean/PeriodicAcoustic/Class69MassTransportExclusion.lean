import PeriodicAcoustic.Class69WeightedCoordinateTransfer
import PeriodicAcoustic.Class69WeightedEllipticity
import PeriodicAcoustic.Class69WeightedPhysicalExclusion

/-! The explicit unweighted conductivity carried by the forward mass chart. -/

noncomputable section

open Set MeasureTheory
open scoped Matrix

namespace PeriodicAcoustic.Class69

open Class35 Class43

attribute [local instance] circleHaarMeasureSpace

def massTransportedField (δ ε : Fin 3 → Cell → ℝ) (B : Field) (ρ : Cell → ℝ) : Field :=
  fun y =>
    let x := displacementMap ε y
    let D := Matrix.of (displacementMatrix δ x)
    (ρ x)⁻¹ • (D * Matrix.of (B x) * Dᵀ)

theorem massTransportedField_present_iff_weighted
    (δ ε : Fin 3 → Cell → ℝ) (hδ : SmoothDisplacement δ) (hε : SmoothDisplacement ε)
    (hl : Function.LeftInverse (displacementLift ε) (displacementLift δ))
    (hr : Function.RightInverse (displacementLift ε) (displacementLift δ))
    (B : Field) (ρ : Cell → ℝ) (hρ : BoundedPotential ρ)
    (hJac : displacementJacobian δ = ρ) (E : ℝ) (k : Phase) :
    Present (massTransportedField δ ε B ρ) k E ↔
      PresentWithPotential B (-(E:ℂ) • potentialOperator ρ hρ) k 0 := by
  have hLeft : Function.LeftInverse (displacementMap ε) (displacementMap δ) := by
    intro x
    obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
    rw [← displacementLift_descends,← displacementLift_descends,hl]
  have hJacNe (x : Cell) : ρ x ≠ 0 := by
    have hh := inverse_displacement_jacobian hδ hε hl x
    rw [hJac] at hh
    exact left_ne_zero_of_mul_eq_one hh
  apply smooth_displacement_forward_jacobian_present_iff_weighted δ ε hδ hε hl hr B
    (massTransportedField δ ε B ρ) ρ hρ hJac _ E k
  intro x
  have hx := hLeft x
  change ρ x • ((ρ (displacementMap ε (displacementMap δ x)))⁻¹ •
    (Matrix.of (displacementMatrix δ (displacementMap ε (displacementMap δ x))) *
      Matrix.of (B (displacementMap ε (displacementMap δ x))) *
      (Matrix.of (displacementMatrix δ (displacementMap ε (displacementMap δ x))))ᵀ)) = _
  rw [hx,smul_smul,mul_inv_cancel₀ (hJacNe x),one_smul]

namespace SeparatedFieldData

variable {ι η : Type*} [Fintype ι] [Nonempty ι] (d : SeparatedFieldData ι)

theorem sourcePencil_allEnergy_isUnit (β : TransversePhase)
    (hm : ∀ y, 0 < d.transverseMass y) (ha : ∀ t, 0 < d.axialConductivity t)
    (hb : ∀ j t, 0 < d.transverseTime j t)
    (hC : ∀ j y (v : Fin 2 → ℝ), v ≠ 0 →
      0 < ∑ i, ∑ l, d.transverseTensor j i l y*(v i*v l))
    (ψ : ℝ → η → TransverseFormVector β) (eig : ℝ → η → ι → ℝ)
    (heig : ∀ E i, d.IsCommonWeakEigenmode β E (ψ E i) (eig E i))
    (hComplete : ∀ E (f : TransverseL2),
      (∀ i, transverseWeightedPair d.transverseMass (ψ E i).val f = 0) → f = 0) :
    ∀ E : ℝ, IsUnit (d.pencil β sourceAxialPhase E) := by
  obtain ⟨a,ha₀,hell⟩ := d.source_elliptic hm ha hb hC
  intro E
  exact d.sourcePencil_isUnit β E ha ha₀ hell (ψ E) (eig E) (heig E) (hComplete E)

/-- The literal pushed conductivity omits each real energy at a real
Bloch phase with the original unit lattice marking. -/
theorem massTransportedField_noFlatOn
    (δ ε : Fin 3 → Cell → ℝ) (hδ : SmoothDisplacement δ) (hε : SmoothDisplacement ε)
    (hl : Function.LeftInverse (displacementLift ε) (displacementLift δ))
    (hr : Function.RightInverse (displacementLift ε) (displacementLift δ))
    (hJac : displacementJacobian δ = d.density) (β : TransversePhase)
    (hm : ∀ y, 0 < d.transverseMass y) (ha : ∀ t, 0 < d.axialConductivity t)
    (hb : ∀ j t, 0 < d.transverseTime j t)
    (hC : ∀ j y (v : Fin 2 → ℝ), v ≠ 0 →
      0 < ∑ i, ∑ l, d.transverseTensor j i l y*(v i*v l))
    (ψ : ℝ → η → TransverseFormVector β) (eig : ℝ → η → ι → ℝ)
    (heig : ∀ E i, d.IsCommonWeakEigenmode β E (ψ E i) (eig E i))
    (hComplete : ∀ E (f : TransverseL2),
      (∀ i, transverseWeightedPair d.transverseMass (ψ E i).val f = 0) → f = 0) :
    NoFlatOn (massTransportedField δ ε d.field d.density) univ := by
  obtain ⟨a,ha₀,hell⟩ := d.source_elliptic hm ha hb hC
  intro E _
  obtain ⟨k,hk⟩ := d.exists_weighted_real_omission β E ha ha₀ hell
    (ψ E) (eig E) (heig E) (hComplete E)
  exact ⟨k,fun hp => hk ((massTransportedField_present_iff_weighted δ ε hδ hε hl hr d.field
    d.density (continuous_boundedPotential d.density_continuous) hJac E k).mp hp)⟩

end SeparatedFieldData

end PeriodicAcoustic.Class69

