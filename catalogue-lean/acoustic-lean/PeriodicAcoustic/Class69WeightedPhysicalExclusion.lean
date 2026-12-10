import PeriodicAcoustic.Class69PhysicalModalFlux
import PeriodicAcoustic.Class69WeakScalarExclusion
import PeriodicAcoustic.Class39ResidualAbsorption

/-! A complete common transverse weak eigenbasis gives the actual
weighted physical complex omission and real-fibre exclusion. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class69

open Class35 Class39 Class43

attribute [local instance] circleHaarMeasureSpace

namespace SeparatedFieldData

variable {ι η : Type*} [Fintype ι] (d : SeparatedFieldData ι)

/-- At the fixed energy the same source phase is injective for every
channel of the actual weighted weak graph. -/
theorem sourcePencil_injective (β : TransversePhase) (E : ℝ)
    (ha : ∀ t, 0 < d.axialConductivity t)
    (ψ : η → TransverseFormVector β) (eig : η → ι → ℝ)
    (heig : ∀ i, d.IsCommonWeakEigenmode β E (ψ i) (eig i))
    (hComplete : ∀ f : TransverseL2,
      (∀ i, transverseWeightedPair d.transverseMass (ψ i).val f = 0) → f = 0) :
    Function.Injective (d.pencil β sourceAxialPhase E) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  let τ (i : η) := weightedTransverseTest d.transverseMass (ψ i).val
  have hTests (f : TransverseL2) (hf : ∀ i, inner ℂ (τ i) f = 0) : f = 0 := by
    apply hComplete f
    intro i
    have h := hf i
    change inner ℂ (weightedTransverseTest d.transverseMass (ψ i).val) f = 0 at h
    rwa [inner_weightedTransverseTest] at h
  apply graph_eq_zero_of_modalAxialExtract_eq_zero τ hTests u
  intro i
  obtain ⟨w,hw⟩ := d.modalWeakFlux_of_kernel β sourceAxialPhase E (ψ i) (eig i) (heig i) u hu
  change w.value = modalAxialExtract (τ i) (formGraphValue 0 u) at hw
  rw [← hw]
  exact w.value_eq_zero_at_source ha

/-- Ellipticity upgrades the actual complex kernel calculation to an
inverse on the physical weak graph. -/
theorem sourcePencil_isUnit (β : TransversePhase) (E : ℝ)
    (ha : ∀ t, 0 < d.axialConductivity t)
    {a : ℝ} (ha₀ : 0 < a) (hell : RealElliptic d.field a)
    (ψ : η → TransverseFormVector β) (eig : η → ι → ℝ)
    (heig : ∀ i, d.IsCommonWeakEigenmode β E (ψ i) (eig i))
    (hComplete : ∀ f : TransverseL2,
      (∀ i, transverseWeightedPair d.transverseMass (ψ i).val f = 0) → f = 0) :
    IsUnit (d.pencil β sourceAxialPhase E) :=
  isUnit_complexPencilWithPotential_of_injective d.field (continuous_boundedField d.field_continuous)
    ha₀ hell _ _ _ (d.sourcePencil_injective β E ha ψ eig heig hComplete)

/-- A real phase omits the actual weighted energy. The density term is
included in the mass potential at the fixed spectral parameter. -/
theorem exists_weighted_real_omission (β : TransversePhase) (E : ℝ)
    (ha : ∀ t, 0 < d.axialConductivity t)
    {a : ℝ} (ha₀ : 0 < a) (hell : RealElliptic d.field a)
    (ψ : η → TransverseFormVector β) (eig : η → ι → ℝ)
    (heig : ∀ i, d.IsCommonWeakEigenmode β E (ψ i) (eig i))
    (hComplete : ∀ f : TransverseL2,
      (∀ i, transverseWeightedPair d.transverseMass (ψ i).val f = 0) → f = 0) :
    ∃ k : Phase, ¬ PresentWithPotential d.field
      (-(E:ℂ) • potentialOperator d.density (continuous_boundedPotential d.density_continuous)) k 0 :=
  exists_real_omission_of_complexPotential_injective d.field (continuous_boundedField d.field_continuous)
      ha₀ hell _ 0 (SeparatedFieldData.phase β sourceAxialPhase)
      (d.sourcePencil_injective β E ha ψ eig heig hComplete)

end SeparatedFieldData

end PeriodicAcoustic.Class69
