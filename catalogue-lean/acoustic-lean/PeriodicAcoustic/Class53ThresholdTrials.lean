import PeriodicAcoustic.Class53ThresholdCount
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-! The stable spectral rank is the variational negative count of the
threshold pencil. The cutoff range realizes the maximal trial dimension. -/

noncomputable section

open Set
open scoped InnerProductSpace Topology

namespace PeriodicAcoustic.Class53

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The threshold pencil is strictly negative on every nonzero vector
in this trial subspace. -/
def ThresholdNegativeTrial (T : H →L[ℂ] H) (τ : ℝ) (W : Submodule ℂ H) : Prop :=
  ∀ u ∈ W, u ≠ 0 → τ * ‖u‖ ^ 2 < (inner ℂ u (T u)).re

private theorem inner_comp_of_fixed (P A : H →L[ℂ] H) (hP : IsSelfAdjoint P) {u : H}
    (hu : P u = u) : inner ℂ u ((P * A) u) = inner ℂ u (A u) := by
  change inner ℂ u (P (A u)) = _
  calc
    _ = inner ℂ (P u) (A u) :=
      ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hP) u (A u)).symm
    _ = _ := by rw [hu]

omit [CompleteSpace H] in
private theorem re_inner_real_smul_self (a : ℝ) (u : H) :
    (inner ℂ u (a • u)).re = a * ‖u‖ ^ 2 := by
  rw [inner_smul_right_eq_smul, inner_self_eq_norm_sq_to_K, Complex.real_smul]
  change (Complex.ofReal a * (Complex.ofReal ‖u‖) ^ (2 : ℕ)).re = _
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

private theorem cfc_shift (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (a : ℝ) :
    cfc (fun t : ℝ => t - a) T = T - a • (1 : H →L[ℂ] H) := by
  rw [cfc_sub (fun t : ℝ => t) (fun _ : ℝ => a) T continuousOn_id continuousOn_const,
    cfc_id' ℝ T hT, cfc_const a T hT, Algebra.algebraMap_eq_smul_one]

private theorem cfc_shift_reverse (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (a : ℝ) :
    cfc (fun t : ℝ => a - t) T = a • (1 : H →L[ℂ] H) - T := by
  rw [cfc_sub (fun _ : ℝ => a) (fun t : ℝ => t) T continuousOn_const continuousOn_id,
    cfc_id' ℝ T hT, cfc_const a T hT, Algebra.algebraMap_eq_smul_one]

private theorem threshold_separation (T : H →L[ℂ] H) {τ : ℝ} (hgap : τ ∉ spectrum ℝ T) :
    ∃ δ > 0, ∀ t ∈ spectrum ℝ T, δ ≤ |t - τ| := by
  have hopen : IsOpen (spectrum ℝ T)ᶜ := (spectrum.isClosed T).isOpen_compl
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen τ hgap
  refine ⟨δ, hδ, fun t ht => le_of_not_gt fun h => hball ?_ ht⟩
  simpa [Metric.mem_ball, Real.dist_eq] using h

/-- The spectral subspace itself is a strict negative trial for the
threshold pencil. -/
theorem resolventThresholdProjection_range_negativeTrial (T : H →L[ℂ] H)
    (hT : IsSelfAdjoint T) {τ : ℝ} (hgap : τ ∉ spectrum ℝ T) :
    ThresholdNegativeTrial T τ (resolventThresholdProjection τ T).toLinearMap.range := by
  let P := resolventThresholdProjection τ T
  have hPs := resolventThresholdProjection_isSelfAdjoint τ T
  obtain ⟨δ, hδ, hSep⟩ := threshold_separation T hgap
  have hf : ContinuousOn (thresholdStep τ) (spectrum ℝ T) := by
    intro x hx
    exact (thresholdStep_continuousAt (show x ≠ τ by rintro rfl; exact hgap hx)).continuousWithinAt
  have hpos : 0 ≤ P * (T - (τ + δ) • (1 : H →L[ℂ] H)) := by
    change 0 ≤ cfc (thresholdStep τ) T * _
    have hg : ContinuousOn (fun t : ℝ => t - (τ + δ)) (spectrum ℝ T) := by fun_prop
    rw [← cfc_shift T hT, ← cfc_mul (thresholdStep τ) (fun t : ℝ => t - (τ + δ)) T hf hg]
    apply cfc_nonneg
    intro x hx
    by_cases h : τ < x
    · simp only [thresholdStep, ite_eq_left h, one_mul]
      have hh := hSep x hx
      rw [abs_of_pos (sub_pos.mpr h)] at hh
      linarith only [hh]
    · simp [thresholdStep, h]
  intro u hu hn
  have huFix : P u = u := by
    obtain ⟨v, rfl⟩ := hu
    exact DFunLike.congr_fun (resolventThresholdProjection_mul_self τ T hgap) v
  have he := (ContinuousLinearMap.nonneg_iff_isPositive.mp hpos).re_inner_nonneg_right u
  rw [inner_comp_of_fixed P _ hPs huFix] at he
  change 0 ≤ (inner ℂ u (T u - (τ + δ) • u)).re at he
  rw [inner_sub_right, Complex.sub_re, re_inner_real_smul_self] at he
  have hd := mul_pos hδ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn))
  nlinarith only [hd, he]

/-- The complement of the spectral subspace cannot contain a strict
negative trial vector. -/
theorem re_inner_le_threshold_of_projection_eq_zero (T : H →L[ℂ] H)
    (hT : IsSelfAdjoint T) {τ : ℝ} (hgap : τ ∉ spectrum ℝ T) {u : H}
    (hu : resolventThresholdProjection τ T u = 0) :
    (inner ℂ u (T u)).re ≤ τ * ‖u‖ ^ 2 := by
  let P := resolventThresholdProjection τ T
  let Q := 1 - P
  have hPs := resolventThresholdProjection_isSelfAdjoint τ T
  have hQs : IsSelfAdjoint Q := by
    change star (1 - P) = 1 - P
    rw [star_sub, star_one, hPs.star_eq]
  have hf : ContinuousOn (thresholdStep τ) (spectrum ℝ T) := by
    intro x hx
    exact (thresholdStep_continuousAt (show x ≠ τ by rintro rfl; exact hgap hx)).continuousWithinAt
  have hQ : Q = cfc (fun x => 1 - thresholdStep τ x) T := by
    change 1 - cfc _ T = _
    rw [cfc_sub _ _ T continuousOn_const hf, cfc_const (1 : ℝ) T hT, map_one]
  have hpos : 0 ≤ Q * (τ • (1 : H →L[ℂ] H) - T) := by
    have hQ₀ : ContinuousOn (fun x : ℝ => 1 - thresholdStep τ x) (spectrum ℝ T) :=
      continuousOn_const.sub hf
    have hg : ContinuousOn (fun t : ℝ => τ - t) (spectrum ℝ T) := by fun_prop
    rw [hQ, ← cfc_shift_reverse T hT,
      ← cfc_mul (fun x : ℝ => 1 - thresholdStep τ x) (fun t : ℝ => τ - t) T hQ₀ hg]
    apply cfc_nonneg
    intro x _
    by_cases h : τ < x
    · simp [thresholdStep, h]
    · simpa [thresholdStep, h] using sub_nonneg.mpr (le_of_not_gt h)
  have huFix : Q u = u := by
    change u - P u = u
    rw [hu, sub_zero]
  have he := (ContinuousLinearMap.nonneg_iff_isPositive.mp hpos).re_inner_nonneg_right u
  rw [inner_comp_of_fixed Q _ hQs huFix] at he
  change 0 ≤ (inner ℂ u (τ • u - T u)).re at he
  rw [inner_sub_right, Complex.sub_re, re_inner_real_smul_self] at he
  exact sub_nonneg.mp he

/-- Every strictly negative trial subspace has dimension at most the
finite rank of the cutoff projection. -/
theorem finrank_le_resolventThresholdCount_of_negativeTrial (T : H →L[ℂ] H)
    (hT : IsSelfAdjoint T) (hcpt : IsCompactOperator T) {τ : ℝ} (hτ : 0 < τ)
    (hgap : τ ∉ spectrum ℝ T) (W : Submodule ℂ H) (hW : ThresholdNegativeTrial T τ W) :
    Module.finrank ℂ W ≤ resolventThresholdCount τ T := by
  let P := resolventThresholdProjection τ T
  have := resolventThresholdProjection_range_finiteDimensional hτ T hT hcpt hgap
  let mapP : W →ₗ[ℂ] P.toLinearMap.range :=
    { toFun := fun x => ⟨P x, ⟨x, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (P.map_add x y)
      map_smul' := fun c x => Subtype.ext (P.map_smul c x) }
  have hinj : Function.Injective mapP := by
    apply (injective_iff_map_eq_zero mapP).mpr
    intro x hx
    have hPx : P x = 0 := congrArg Subtype.val hx
    apply Subtype.ext
    change (x : H) = 0
    by_contra hne
    exact (not_lt_of_ge (re_inner_le_threshold_of_projection_eq_zero T hT hgap hPx))
      (hW x x.property hne)
  exact LinearMap.finrank_le_finrank_of_injective hinj

end PeriodicAcoustic.Class53
