import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Tactic

/-! The phase cancellation and its sharp form-norm estimate. -/

noncomputable section

open Filter MeasureTheory
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.NodalWinding

/-- On a lifted chart the shift by the character covector is cancelled
exactly by its exponential phase. The parameter is one chart coordinate. -/
theorem covariant_derivative_exp_gauge (a ω k t : ℝ) (f : ℝ → ℂ) (df : ℂ)
    (hf : HasDerivAt f df t) :
    let g (s : ℝ) := Complex.exp (-Complex.I * ((a + ω * s : ℝ) : ℂ));
    -Complex.I * deriv (fun s => g s * f s) t + ((k + ω : ℝ) : ℂ) * (g t * f t) =
      g t * (-Complex.I * df + (k : ℂ) * f t) := by
  intro g
  have h : HasDerivAt (fun s : ℝ => a + ω * s) ω t := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul ω).const_add a
  have hg : HasDerivAt g (g t * (-Complex.I * (ω : ℂ))) t := (h.ofReal_comp.const_mul (-Complex.I)).cexp
  change -Complex.I * deriv (g * f) t + ((k + ω : ℝ) : ℂ) * (g t * f t) = _
  rw [(hg.mul hf).deriv, Complex.ofReal_add]
  have hi := Complex.I_sq
  linear_combination (ω : ℂ) * g t * f t * hi

/-- Multiplication by the descended phase leaves both local quadratic
pairings unchanged. Apply this to the covariant gradient and to the value. -/
theorem unit_phase_preserves_quadratic_pairing {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : H →L[ℂ] H) (v : H) (c : Circle) :
    inner ℂ ((c : ℂ) • v) (M ((c : ℂ) • v)) = inner ℂ v (M v) := by
  have hc : (starRingEnd ℂ) (c : ℂ) * (c : ℂ) = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow,
      Complex.ofReal_one]
  rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, hc, one_mul]

private theorem orthogonal_nodal_sum_sq {J H : Type*} [Fintype J]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (c : J → ℂ)
    (f : J → H) (h : ∀ i j, i ≠ j → inner ℂ (f i) (f j) = 0) :
    ‖∑ j, c j • f j‖^2 = ∑ j, ‖c j‖^2 * ‖f j‖^2 := by
  classical
  have hPair : inner ℂ (∑ j, c j • f j) (∑ j, c j • f j) =
      ∑ j, inner ℂ (c j • f j) (c j • f j) := by
    simp only [sum_inner, inner_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
    intro j _ hn
    rw [inner_smul_left, inner_smul_right, h j i hn, mul_zero, mul_zero]
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), hPair]
  simp only [RCLike.re_eq_complex_re, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← RCLike.re_eq_complex_re, ← norm_sq_eq_re_inner (𝕜 := ℂ), norm_smul, mul_pow]

/-- An exact Rayleigh identity survives taking the span of orthogonal nodal
pieces. The two orthogonalities come from the disjoint nodal supports. -/
theorem orthogonal_nodal_modes_form_identity {J G M : Type*} [Fintype J]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    (gradient : J → G) (mass : J → M) (c : J → ℂ) (E : ℝ)
    (hG : ∀ i j, i ≠ j → inner ℂ (gradient i) (gradient j) = 0)
    (hM : ∀ i j, i ≠ j → inner ℂ (mass i) (mass j) = 0)
    (hRay : ∀ j, ‖gradient j‖^2 = E * ‖mass j‖^2) :
    ‖∑ j, c j • gradient j‖^2 = E * ‖∑ j, c j • mass j‖^2 := by
  rw [orthogonal_nodal_sum_sq c gradient hG, orthogonal_nodal_sum_sq c mass hM, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [hRay j]; ring

/-- A square-root coefficient has the sharp directional bound supplied by
the operator norm of the original coefficient. -/
theorem square_root_action_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : H →L[ℂ] H) (x : H) (Astar : ℝ) (hA : ‖A‖ ≤ Astar)
    (hB : ‖B x‖^2 = (inner ℂ x (A x)).re) : ‖B x‖ ≤ ‖x‖ * Real.sqrt Astar := by
  have hStar : 0 ≤ Astar := (norm_nonneg A).trans hA
  have h : (inner ℂ x (A x)).re ≤ Astar * ‖x‖^2 := by
    calc
      _ ≤ ‖inner ℂ x (A x)‖ := Complex.re_le_norm _
      _ ≤ ‖x‖ * ‖A x‖ := norm_inner_le_norm (𝕜 := ℂ) _ _
      _ ≤ ‖x‖ * (‖A‖ * ‖x‖) := mul_le_mul_of_nonneg_left (A.le_opNorm x) (norm_nonneg _)
      _ = ‖A‖ * ‖x‖^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hA (sq_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [hB, mul_pow, Real.sq_sqrt hStar, mul_comm]
  exact h

/-- The pointwise square-root identity for the positive principal tensor. -/
theorem square_root_action_identity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : H →L[ℂ] H) (hB : ∀ v w, inner ℂ (B v) w = inner ℂ v (B w))
    (hSquare : B.comp B = A) (x : H) :
    ‖B x‖^2 = (inner ℂ x (A x)).re := by
  rw [← hSquare, ContinuousLinearMap.comp_apply, ← hB x (B x)]
  exact norm_sq_eq_re_inner (𝕜 := ℂ) (B x)

/-- In the shifted form's orthogonal sum only the gradient summand changes.
This pointwise computation gives precisely the factor `sqrt(Astar / ρstar)`
when the form norm is compared with the weighted mass norm. -/
theorem shifted_form_increment_L2
    {X H F : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (liftGrad : H →ₗᵢ[ℂ] F) (G₀ G₁ : Lp F 2 μ) (u mass : Lp ℂ 2 μ)
    (ω : H) (A B : X → H →L[ℂ] H) (ρ : X → ℝ) (Astar ρstar : ℝ)
    (hρstar : 0 < ρstar)
    (hρ : ∀ᵐ x ∂μ, ρstar ≤ ρ x)
    (hA : ∀ᵐ x ∂μ, ‖A x‖ ≤ Astar)
    (hB : ∀ᵐ x ∂μ, ‖B x ω‖^2 = (inner ℂ ω (A x ω)).re)
    (hMass : ∀ᵐ x ∂μ, mass x = (Real.sqrt (ρ x) : ℂ) * u x)
    (hDiff : ∀ᵐ x ∂μ, G₁ x - G₀ x = liftGrad (u x • B x ω)) :
    ‖G₁ - G₀‖ ≤ ‖ω‖ * Real.sqrt (Astar / ρstar) * ‖mass‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hρ, hA, hB, hMass, hDiff, Lp.coeFn_sub G₁ G₀] with x hρx hAx hBx hMx hDx hS
  change (G₁ - G₀) x = G₁ x - G₀ x at hS
  rw [hS, hDx, LinearIsometry.norm_map, norm_smul, hMx, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hratio : Real.sqrt Astar ≤ Real.sqrt (Astar / ρstar) * Real.sqrt (ρ x) := by
    rw [Real.sqrt_div (show 0 ≤ Astar from (norm_nonneg _).trans hAx)]
    have hs : 0 < Real.sqrt ρstar := Real.sqrt_pos.2 hρstar
    calc
      Real.sqrt Astar = (Real.sqrt Astar / Real.sqrt ρstar) * Real.sqrt ρstar :=
        (div_mul_cancel₀ _ hs.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hρx)
        (div_nonneg (Real.sqrt_nonneg _) hs.le)
  calc
    _ ≤ ‖u x‖ * (‖ω‖ * Real.sqrt Astar) :=
      mul_le_mul_of_nonneg_left (square_root_action_le _ _ _ _ hAx hBx) (norm_nonneg _)
    _ ≤ ‖u x‖ * (‖ω‖ * (Real.sqrt (Astar / ρstar) * Real.sqrt (ρ x))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hratio (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

end PeriodicAcoustic.NodalWinding
