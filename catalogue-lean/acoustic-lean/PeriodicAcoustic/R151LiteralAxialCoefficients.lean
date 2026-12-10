import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-! Positivity and axial reflection of the literal two-generator family. -/

noncomputable section

namespace PeriodicAcoustic.Remark151

def literalAxialAmplitude (N : ℕ) (d c e θ : ℝ) : ℝ :=
  d + c * Real.cos θ ^ (2*N-1) + e * Real.cos θ ^ (2*N+3)

/-- The real angular sum with coefficients at `(1,0)`, `(N,1)`, and their negatives. -/
def literalAxialCoefficient (N : ℕ) (a b d c e θ φ ψ : ℝ) : ℝ :=
  a + 2*b*Real.cos φ + 2*literalAxialAmplitude N d c e θ * Real.cos ((N : ℝ)*φ+ψ)

theorem literalAxialAmplitude_abs_le (N : ℕ) (d c e θ : ℝ) :
    |literalAxialAmplitude N d c e θ| ≤ |d| + |c| + |e| := by
  have hx (w : ℝ) (j : ℕ) : |w * Real.cos θ ^ j| ≤ |w| := by
    rw [abs_mul,abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _))
  unfold literalAxialAmplitude
  calc
    _ ≤ |d+c*Real.cos θ^(2*N-1)| + |e*Real.cos θ^(2*N+3)| := abs_add_le _ _
    _ ≤ (|d| + |c*Real.cos θ^(2*N-1)|) + |e*Real.cos θ^(2*N+3)| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add le_rfl (hx c _)) (hx e _)

theorem literalAxialCoefficient_bound (N : ℕ) (a b d c e θ φ ψ : ℝ) :
    |literalAxialCoefficient N a b d c e θ φ ψ - a| ≤ 2*(|b|+|d|+|c|+|e|) := by
  have hx (w t : ℝ) : |2*w*Real.cos t| ≤ 2*|w| := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  unfold literalAxialCoefficient
  rw [show a+2*b*Real.cos φ+2*literalAxialAmplitude N d c e θ*Real.cos ((N : ℝ)*φ+ψ)-a =
    2*b*Real.cos φ+2*literalAxialAmplitude N d c e θ*Real.cos ((N : ℝ)*φ+ψ) by ring]
  have hsum := abs_add_le (2*b*Real.cos φ) (2*literalAxialAmplitude N d c e θ*Real.cos ((N : ℝ)*φ+ψ))
  have hb := hx b φ
  have hα := hx (literalAxialAmplitude N d c e θ) ((N : ℝ)*φ+ψ)
  have ham := literalAxialAmplitude_abs_le N d c e θ
  linarith

theorem literalAxialCoefficient_positive (N : ℕ) (a b d c e θ φ ψ : ℝ)
    (h : 2*(|b|+|d|+|c|+|e|) < a) :
    0 < literalAxialCoefficient N a b d c e θ φ ψ := by
  have hz := abs_le.mp (literalAxialCoefficient_bound N a b d c e θ φ ψ)
  linarith

theorem literalAxialCoefficient_reflection (N : ℕ) (a b d c e θ φ ψ : ℝ) :
    literalAxialCoefficient N a b d c e (-θ) φ ψ = literalAxialCoefficient N a b d c e θ φ ψ := by
  simp only [literalAxialCoefficient,literalAxialAmplitude,Real.cos_neg]


end PeriodicAcoustic.Remark151
