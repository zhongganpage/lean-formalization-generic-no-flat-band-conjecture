import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! A bounded static coefficient array inherits the uniform tilt bound of
the optical averaging kernels on the real position cell. -/

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace PeriodicAcoustic.Remark098

/-- At the frozen positive branch the longitude derivative is the same
purely imaginary number at every point of the optical profile. -/
theorem frozen_longitude_derivative (D ρ U root Lminus : ℝ)
    (hρ : D*ρ^2 = 1) (hroot : root ≠ 0) (hL : Lminus ≠ 0) :
    2*(D : ℂ)*(Complex.I*(U : ℂ)*(ρ : ℂ)*(root : ℂ))*
        ((ρ : ℂ)/((Lminus : ℂ)*(root : ℂ))) =
      Complex.I*((2*U/Lminus : ℝ) : ℂ) := by
  have hρ' : (D : ℂ)*(ρ : ℂ)^2 = 1 := by exact_mod_cast hρ
  have hroot' : (root : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hroot
  have hL' : (Lminus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
  push_cast
  calc
    _ = (Complex.I*(2*(U : ℂ)/(Lminus : ℂ))) * ((D : ℂ)*(ρ : ℂ)^2) := by
      field_simp
    _ = _ := by rw [hρ',mul_one]

theorem averaged_bounded_array_variation {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]
    (B K₀ K₁ : X → Fin 6 → ℂ) {M C tilt : ℝ} (hM : 0 ≤ M)
    (hB : ∀ᵐ x ∂μ, ∀ i, ‖B x i‖ ≤ M)
    (hK : ∀ᵐ x ∂μ, ∀ i, ‖K₁ x i - K₀ x i‖ ≤ C*tilt)
    (h₀ : Integrable (fun x => ∑ i, B x i*K₀ x i) μ)
    (h₁ : Integrable (fun x => ∑ i, B x i*K₁ x i) μ) :
    ‖(∫ x, ∑ i, B x i*K₁ x i ∂μ) - (∫ x, ∑ i, B x i*K₀ x i ∂μ)‖ ≤
      6*M*C*tilt*μ.real Set.univ := by
  rw [← integral_sub h₁ h₀]
  have hbound : ∀ᵐ x ∂μ,
      ‖(∑ i, B x i*K₁ x i) - (∑ i, B x i*K₀ x i)‖ ≤ 6*M*(C*tilt) := by
    filter_upwards [hB,hK] with x hb hk
    rw [← Finset.sum_sub_distrib]
    simp only [← mul_sub]
    have h (i : Fin 6) : ‖B x i*(K₁ x i-K₀ x i)‖ ≤ M*(C*tilt) := by
      rw [norm_mul]
      exact mul_le_mul (hb i) (hk i) (norm_nonneg _) hM
    calc
      _ ≤ ∑ i, ‖B x i*(K₁ x i-K₀ x i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin 6, M*(C*tilt) := Finset.sum_le_sum (fun i _ => h i)
      _ = _ := by simp; ring
  exact (norm_integral_le_of_norm_le_const hbound).trans (le_of_eq (by ring))


end PeriodicAcoustic.Remark098
