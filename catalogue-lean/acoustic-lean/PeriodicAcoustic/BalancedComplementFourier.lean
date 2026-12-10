import PeriodicAcoustic.EtaBalancedRayReduction
import Mathlib.Tactic

/-! The literal Fourier gap on the complement of the balanced plane waves. -/

noncomputable section

open UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Remark158

open Inertia.R159

attribute [local instance] circleHaarMeasureSpace

private def angularLabel (negative : Bool) (n : Index) : ℤ :=
  if negative then n 1 + n 2 else n 1 - n 2

private theorem balanced_mode_of_zero_labels (negative : Bool) (n : Index)
    (h₀ : n 0 = 0) (h₁ : angularLabel negative n = 0) :
    n = etaBalancedMode negative (n 1) := by
  funext j
  fin_cases j
  · simpa [etaBalancedMode, Class49.g] using h₀
  · simp [etaBalancedMode, Class49.g]
  · cases negative <;> simp [angularLabel] at h₁ <;>
      simp [etaBalancedMode, Class49.g] <;> omega

private theorem coeff_eq_zero_of_balanced_mode (negative : Bool) (f : CellL2)
    (hf : f ∈ (etaBalancedPlaneSpace negative)ᗮ) (n : ℤ) :
    mFourierCoeff f (etaBalancedMode negative n) = 0 := by
  rw [← mFourierBasis_repr, HilbertBasis.repr_apply_apply]
  exact (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span ⟨n,rfl⟩)

private theorem angularDifference_coeff (negative : Bool) (b : ℝ)
    (u : FormVector (etaBalancedPhase negative b)) (n : Index) :
    mFourierCoeff (u.grad 1 - ((if negative then (-1 : ℝ) else 1) : ℂ) • u.grad 2) n =
      ((2 * Real.pi * (angularLabel negative n : ℝ) : ℝ) : ℂ) * mFourierCoeff u.val n := by
  rw [← coefficientCLM_apply n, map_sub, map_smul]
  simp only [coefficientCLM_apply, smul_eq_mul, u.grad_coeff]
  have ht : momentum (etaBalancedPhase negative b) n 1 -
      (if negative then (-1 : ℝ) else 1) * momentum (etaBalancedPhase negative b) n 2 =
        2 * Real.pi * (angularLabel negative n : ℝ) := by
    cases negative <;> simp [etaBalancedPhase, angularLabel, momentum] <;> ring
  rw [← ht]
  cases negative <;> simp <;> ring

private theorem int_sq_ge_one {n : ℤ} (hn : n ≠ 0) : (1 : ℝ) ≤ (n : ℝ)^2 := by
  have h : (1 : ℤ) ≤ n^2 := by
    have hp := sq_pos_of_ne_zero hn
    omega
  exact_mod_cast h

/-- On the orthogonal complement of the known modes, at least one of the
integer axial and angular-difference labels is nonzero. -/
theorem etaBalancedPlaneComplement_fourier_gap (negative : Bool) (b : ℝ)
    (u : FormVector (etaBalancedPhase negative b))
    (hu : u.val ∈ (etaBalancedPlaneSpace negative)ᗮ) :
    4 * Real.pi^2 * ‖u.val‖^2 ≤ ‖u.grad 0‖^2 +
      ‖u.grad 1 - ((if negative then (-1 : ℝ) else 1) : ℂ) • u.grad 2‖^2 := by
  let d := u.grad 1 - ((if negative then (-1 : ℝ) else 1) : ℂ) • u.grad 2
  change 4 * Real.pi^2 * ‖u.val‖^2 ≤ ‖u.grad 0‖^2 + ‖d‖^2
  have hs (f : CellL2) : HasSum (fun n : Index => ‖mFourierCoeff f n‖^2) (‖f‖^2) :=
    ((mass_eq_norm f).symm.trans (mass_fourierCoeff f)).symm ▸ hasSum_sq_mFourierCoeff f
  let h₀ := hs (u.grad 0)
  let h₁ := hs d
  rw [← (hs u.val).tsum_eq, ← tsum_mul_left, ← (h₀.add h₁).tsum_eq]
  apply ((hs u.val).summable.mul_left _).tsum_le_tsum _ (h₀.add h₁).summable
  intro n
  have hg₀ : mFourierCoeff (u.grad 0) n =
      ((2 * Real.pi * (n 0 : ℝ) : ℝ) : ℂ) * mFourierCoeff u.val n := by
    simpa [momentum, etaBalancedPhase] using u.grad_coeff 0 n
  have hg₁ := angularDifference_coeff negative b u n
  change _ ≤ ‖mFourierCoeff (u.grad 0) n‖^2 + ‖mFourierCoeff d n‖^2
  rw [hg₀, show mFourierCoeff d n = _ from hg₁]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  by_cases hn : n 0 = 0 ∧ angularLabel negative n = 0
  · have he := balanced_mode_of_zero_labels negative n hn.1 hn.2
    have hz := coeff_eq_zero_of_balanced_mode negative u.val hu (n 1)
    rw [← he] at hz
    rw [hz]
    simp
  have hLabels : 1 ≤ (n 0 : ℝ)^2 + (angularLabel negative n : ℝ)^2 := by
    by_cases h : n 0 = 0
    · exact (int_sq_ge_one (fun h' => hn ⟨h,h'⟩)).trans
        (le_add_of_nonneg_left (sq_nonneg _))
    · exact (int_sq_ge_one h).trans (le_add_of_nonneg_right (sq_nonneg _))
  have hWeight := mul_le_mul_of_nonneg_left hLabels (by positivity : 0 ≤ 4 * Real.pi^2)
  have hMass := mul_le_mul_of_nonneg_right hWeight (sq_nonneg ‖mFourierCoeff u.val n‖)
  calc
    _ = (4 * Real.pi^2 * 1) * ‖mFourierCoeff u.val n‖^2 := by rw [mul_one]
    _ ≤ (4 * Real.pi^2 * ((n 0 : ℝ)^2 + (angularLabel negative n : ℝ)^2)) *
        ‖mFourierCoeff u.val n‖^2 := hMass
    _ = _ := by ring


end PeriodicAcoustic.Remark158
