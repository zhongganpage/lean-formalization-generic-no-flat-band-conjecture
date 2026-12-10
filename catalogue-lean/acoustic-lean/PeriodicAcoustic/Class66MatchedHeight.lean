import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Exact mass matching and the uniform high-energy scale for
a transversely moving matched coefficient. -/

noncomputable section

namespace PeriodicAcoustic.Class66

def matchedAxialCoefficient (α γ : ℝ) : ℝ := α/(1+γ*α)

def matchedHeight (τ₀ γ E : ℝ) : ℝ := Real.sqrt (τ₀^2+γ*E)

theorem matchedScale_pos {α γ : ℝ} (hα : 0 < α) (hγ : 0 ≤ γ) :
    0 < 1+γ*α := by positivity

theorem matchedAxialCoefficient_pos {α γ : ℝ} (hα : 0 < α) (hγ : 0 ≤ γ) :
    0 < matchedAxialCoefficient α γ :=
  div_pos hα (matchedScale_pos hα hγ)

theorem reciprocal_matchedScale (α γ : ℝ) (hScale : 1+γ*α ≠ 0) :
    (1+γ*α)⁻¹ = 1-γ*matchedAxialCoefficient α γ := by
  unfold matchedAxialCoefficient
  field_simp
  ring

theorem matchedHeight_sq (τ₀ γ E : ℝ) (hγ : 0 ≤ γ) (hE : 0 ≤ E) :
    matchedHeight τ₀ γ E ^ 2 = τ₀^2+γ*E :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (mul_nonneg hγ hE))

theorem matchedHeight_ge {τ₀ γ E : ℝ} (hτ₀ : 0 ≤ τ₀) (hγ : 0 ≤ γ) (hE : 0 ≤ E) :
    τ₀ ≤ matchedHeight τ₀ γ E := by
  exact (Real.le_sqrt hτ₀ (add_nonneg (sq_nonneg _) (mul_nonneg hγ hE))).mpr
    (le_add_of_nonneg_right (mul_nonneg hγ hE))

/-- The increasing imaginary phase cancels exactly the energy-dependent
part of the real material term after the two-sided scalar conjugation. -/
theorem matchedHeight_real_mass (α τ₀ γ E : ℝ)
    (hα : 0 < α) (hγ : 0 ≤ γ) (hE : 0 ≤ E) :
    -(matchedHeight τ₀ γ E ^ 2)*matchedAxialCoefficient α γ-E*(1+γ*α)⁻¹ =
      -τ₀^2*matchedAxialCoefficient α γ-E := by
  rw [matchedHeight_sq τ₀ γ E hγ hE,reciprocal_matchedScale α γ (matchedScale_pos hα hγ).ne']
  ring

theorem one_add_matchedHeight_sq_le (τ₀ γ E : ℝ) (hγ : 0 ≤ γ) (hE : 0 ≤ E) :
    (1+matchedHeight τ₀ γ E)^2 ≤ 2*(1+τ₀^2+γ*E) := by
  have h := sq_nonneg (matchedHeight τ₀ γ E-1)
  have hSq := matchedHeight_sq τ₀ γ E hγ hE
  nlinarith only [h,hSq]

/-- Any quadratic shell interaction cutoff with the stated height scale
is strictly below the energy beyond an explicit finite threshold. The
threshold is uniform in the whole displayed small matching range. -/
theorem matchedHeight_quadraticCutoff_lt (K τ₀ γ E : ℝ) (hK : 0 < K)
    (hγ : 0 ≤ γ) (hγMax : γ ≤ 1/(4*K)) (hE : 4*K*(1+τ₀^2) < E) :
    K*(1+matchedHeight τ₀ γ E)^2 < E := by
  have hK₀ : 0 < 4*K*(1+τ₀^2) := by positivity
  have hE₀ : 0 < E := hK₀.trans hE
  have hγK : γ*(4*K) ≤ 1 := (le_div_iff₀ (by positivity : 0 < 4*K)).mp hγMax
  have hSlope : 2*K*γ ≤ 1/2 := by linarith only [hγK]
  have hLinear : 2*K*γ*E ≤ (1/2)*E := mul_le_mul_of_nonneg_right hSlope hE₀.le
  calc
    K*(1+matchedHeight τ₀ γ E)^2 ≤ K*(2*(1+τ₀^2+γ*E)) :=
      mul_le_mul_of_nonneg_left (one_add_matchedHeight_sq_le τ₀ γ E hγ hE₀.le) hK.le
    _ < E := by linarith only [hLinear,hE]

end PeriodicAcoustic.Class66
