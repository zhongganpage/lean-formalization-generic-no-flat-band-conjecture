import PeriodicAcoustic.Class227WindowCertificate
import PeriodicAcoustic.EtaBalancedRayModes
import PeriodicAcoustic.SmoothScalarConductivity

/-! Continuous axial profiles include the smooth pointwise increases
specified in the Class 227 catalogue entry. -/

noncomputable section

open UnitAddTorus Set
open scoped ComplexOrder

namespace PeriodicAcoustic.Inertia.R159

def class227AxialProfileField (ε : ℝ) (a : Cell → ℝ) : Field :=
  fun x i j => if i = 0 ∧ j = 0 then a x else etaField ε x i j

theorem noFlatOn_class227_continuousAxial_of_finite_certificates
    (ε : ℝ) (hε : |ε| < 1) (a : Cell → ℝ) (ha : Continuous a)
    (haLower : ∀ x, Class49.alpha x ≤ a x)
    (hPlus : (class227CoreMatrix 1 (104/25)).PosDef)
    (hMinus : (class227CoreMatrix (-1) (104/25)).PosDef) :
    NoFlatOn (class227AxialProfileField ε a) (Icc 0 ((104/25 : ℝ)*Real.pi^2)) := by
  let d := a-Class49.alpha
  have hAlpha : Continuous Class49.alpha :=
    Class49.tensor.field_continuous 0 0 |>.congr Class49.field_axial
  have hd : BoundedPotential d := continuous_boundedPotential (ha.sub hAlpha)
  have hB : BoundedField (class227AxialProfileField ε a) := by
    apply continuous_boundedField
    intro i j
    by_cases hij : i = 0 ∧ j = 0
    · simpa [class227AxialProfileField, hij] using ha
    · have h := (etaRealTensor ε).field_continuous i j
      rw [etaRealTensor_field_eq] at h
      simpa [class227AxialProfileField, hij] using h
  refine noFlatOn_class227_raisedAxial_of_finite_certificates ε hε _ hB d hd
    (fun x => sub_nonneg.mpr (haLower x)) ?_ hPlus hMinus
  intro x i j
  by_cases hij : i = 0 ∧ j = 0
  · obtain ⟨rfl,rfl⟩ := hij
    simp [class227AxialProfileField, etaField, d]
  · simp [class227AxialProfileField, hij]

end PeriodicAcoustic.Inertia.R159
