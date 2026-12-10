import PeriodicAcoustic.SignedProbeStability
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Exact pointwise and averaged optical cancellations at zero tilt. -/

noncomputable section

open MeasureTheory

namespace PeriodicAcoustic.Remark098

def frozenSamples (B : Fin 6 → ℂ) (U y mρ root Lminus : ℂ) : SignSamples := fun s ω =>
  (mρ/(Lminus*root))*quadraticSamples B (U*y) U (Complex.I*U*mρ*root) s ω

theorem frozen_axial_projection (B : Fin 6 → ℂ) (U y mρ root Lminus : ℂ)
    (hr : root ≠ 0) (hL : Lminus ≠ 0) :
    axialProjection (frozenSamples B U y mρ root Lminus) =
      (Complex.I*U^2*y/Lminus) * (2*B 4*mρ^2) := by
  have hmove : axialProjection (frozenSamples B U y mρ root Lminus) =
      (mρ/(Lminus*root))*axialProjection (quadraticSamples B (U*y) U (Complex.I*U*mρ*root)) := by
    unfold axialProjection frozenSamples
    ring
  rw [hmove,axialProjection_quadratic]
  field_simp

theorem frozen_transverse_projection (B : Fin 6 → ℂ) (U y mρ root Lminus : ℂ)
    (hr : root ≠ 0) (hL : Lminus ≠ 0) :
    transverseProjection (frozenSamples B U y mρ root Lminus) =
      (Complex.I*U^2/Lminus) * (2*B 5*mρ^2) := by
  have hmove : transverseProjection (frozenSamples B U y mρ root Lminus) =
      (mρ/(Lminus*root))*transverseProjection (quadraticSamples B (U*y) U (Complex.I*U*mρ*root)) := by
    unfold transverseProjection frozenSamples
    ring
  rw [hmove,transverseProjection_quadratic]
  field_simp

private theorem integral_axialProjection {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → SignSamples) (h : ∀ i j, Integrable (fun x => f x i j) μ) :
    axialProjection (fun i j => ∫ x, f x i j ∂μ) = ∫ x, axialProjection (f x) ∂μ := by
  unfold axialProjection
  have h₁ : Integrable (fun x => f x true true + f x true false) μ := (h true true).add (h true false)
  have h₂ : Integrable (fun x => f x true true + f x true false - f x false true) μ := h₁.sub (h false true)
  rw [integral_div,integral_sub h₂ (h false false),integral_sub h₁ (h false true),integral_add (h true true) (h true false)]

private theorem integral_transverseProjection {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → SignSamples) (h : ∀ i j, Integrable (fun x => f x i j) μ) :
    transverseProjection (fun i j => ∫ x, f x i j ∂μ) = ∫ x, transverseProjection (f x) ∂μ := by
  unfold transverseProjection
  have h₁ : Integrable (fun x => f x true true - f x true false) μ := (h true true).sub (h true false)
  have h₂ : Integrable (fun x => f x true true - f x true false + f x false true) μ := h₁.add (h false true)
  rw [integral_div,integral_sub h₂ (h false false),integral_add h₁ (h false true),integral_sub (h true true) (h true false)]

theorem averaged_frozen_axial_projection {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (B : X → Fin 6 → ℂ) (mρ root : X → ℂ) (U y Lminus : ℂ) (hr : ∀ x, root x ≠ 0) (hL : Lminus ≠ 0)
    (h : ∀ i j, Integrable (fun x => frozenSamples (B x) U y (mρ x) (root x) Lminus i j) μ) :
    axialProjection (fun i j => ∫ x, frozenSamples (B x) U y (mρ x) (root x) Lminus i j ∂μ) =
      (Complex.I*U^2*y/Lminus) * (∫ x, 2*B x 4*(mρ x)^2 ∂μ) := by
  rw [integral_axialProjection _ _ h, ← integral_const_mul]
  congr with x
  exact frozen_axial_projection (B x) U y (mρ x) (root x) Lminus (hr x) hL

theorem averaged_frozen_transverse_projection {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (B : X → Fin 6 → ℂ) (mρ root : X → ℂ) (U y Lminus : ℂ) (hr : ∀ x, root x ≠ 0) (hL : Lminus ≠ 0)
    (h : ∀ i j, Integrable (fun x => frozenSamples (B x) U y (mρ x) (root x) Lminus i j) μ) :
    transverseProjection (fun i j => ∫ x, frozenSamples (B x) U y (mρ x) (root x) Lminus i j ∂μ) =
      (Complex.I*U^2/Lminus) * (∫ x, 2*B x 5*(mρ x)^2 ∂μ) := by
  rw [integral_transverseProjection _ _ h, ← integral_const_mul]
  congr with x
  exact frozen_transverse_projection (B x) U y (mρ x) (root x) Lminus (hr x) hL

theorem frozen_axial_target (U y Lplus Lminus : ℂ) (hL : Lminus ≠ 0) :
    axialProjection (fun s _ => sampleSign s*U*y*(Complex.I*U*Lplus)) =
      (Complex.I*U^2*y/Lminus)*(Lplus*Lminus) := by
  simp only [axialProjection,sampleSign,ite_true,Bool.false_eq_true,ite_false]
  field_simp
  ring

theorem frozen_transverse_target (U Lplus Lminus WLminus : ℂ) :
    transverseProjection (fun _ ω => sampleSign ω*(2*Complex.I*U^2*Lplus*WLminus/Lminus)) =
      (Complex.I*U^2/Lminus)*(2*Lplus*WLminus) := by
  simp only [transverseProjection,sampleSign,ite_true,Bool.false_eq_true,ite_false,div_eq_mul_inv]
  ring


end PeriodicAcoustic.Remark098
