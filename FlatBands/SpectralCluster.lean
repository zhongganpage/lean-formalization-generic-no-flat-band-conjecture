import FlatBands.SpectralContour
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Local finite-dimensional spectral clusters

Around any nonzero eigenvalue of a compact self-adjoint operator, choose a
circle in the resolvent set that excludes zero. For a locally analytic
family, this gives a locally analytic, constant-rank family of projections.
-/

open Metric Module.End Set TopologicalSpace

noncomputable section

namespace FlatBands

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem countable_eigenvalues_of_symmetric [SeparableSpace H]
    {R : H →L[ℂ] H} (hR : R.IsSymmetric) :
    {μ : ℂ | HasEigenvalue R.toLinearMap μ}.Countable := by
  let I := {μ : ℂ // HasEigenvalue R.toLinearMap μ}
  have hex (μ : I) : ∃ u ∈ eigenspace R.toLinearMap (μ : ℂ), ‖u‖ = 1 := by
    obtain ⟨v, hv, hv0⟩ := μ.property.exists_hasEigenvector
    let c : ℂ := ((‖v‖ : ℝ) : ℂ)⁻¹
    refine ⟨c • v, Submodule.smul_mem _ c hv, ?_⟩
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
  choose v hv hnorm using hex
  have hsep {i j : I} (hij : i ≠ j) : 1 ≤ dist (v i) (v j) := by
    have horth : inner ℂ (v i) (v j) = 0 :=
      hR.orthogonalFamily_eigenspaces (fun heq => hij (Subtype.ext heq))
        ⟨v i, hv i⟩ ⟨v j, hv j⟩
    have horth' : inner ℂ (v i) (-v j) = 0 := by rw [inner_neg_right, horth, neg_zero]
    have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (v i) (-v j) horth'
    rw [norm_neg, hnorm, hnorm, ← sub_eq_add_neg, ← dist_eq_norm] at hsq
    nlinarith only [hsq, dist_nonneg (x := v i) (y := v j)]
  obtain ⟨D, hD, hDense⟩ := exists_countable_dense H
  have hnear (μ : I) : ∃ d : D, dist (v μ) (d : H) < (1 / 2 : ℝ) := by
    obtain ⟨d, hd, hdist⟩ := hDense.exists_dist_lt (v μ) (by norm_num : (0 : ℝ) < 1 / 2)
    exact ⟨⟨d, hd⟩, hdist⟩
  choose f hf using hnear
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hi := hf i
    have hj := hf j
    rw [← hij] at hj
    have ht := dist_triangle_right (v i) (v j) (f i : H)
    linarith [hsep hne]
  let _ : Countable D := hD.to_subtype
  exact hf_inj.countable

/-- A nonzero center admits an arbitrarily small positive circle in the
resolvent set that excludes zero from the closed disk. -/
theorem exists_compact_resolvent_circleWithin [SeparableSpace H]
    {R : H →L[ℂ] H} (hK : IsCompactOperator R) (hS : R.IsSymmetric)
    {μ : ℂ} (hμ : μ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < ε ∧ (0 : ℂ) ∉ closedBall μ r ∧
      ∀ z : sphere μ r, IsUnit ((z : ℂ) • (1 : H →L[ℂ] H) - R) := by
  let bad := (fun z : ℂ => dist z μ) '' {z | HasEigenvalue R.toLinearMap z}
  have hbad : bad.Countable := (countable_eigenvalues_of_symmetric hS).image _
  let b := min ‖μ‖ ε
  have hb : 0 < b := lt_min (norm_pos_iff.mpr hμ) hε
  have hI : ¬ (Ioo (0 : ℝ) b).Countable := by
    intro hc
    have hz := hc.measure_zero MeasureTheory.volume
    rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at hz
    exact hb.not_ge hz
  have hns : ¬ Ioo 0 b ⊆ bad := fun h => hI (hbad.mono h)
  obtain ⟨r, ⟨hr, hrb⟩, hgood⟩ := not_subset_iff_exists_mem_notMem.mp hns
  have hrμ : r < ‖μ‖ := hrb.trans_le (min_le_left _ _)
  have hd : (0 : ℂ) ∉ closedBall μ r := by
    intro hmem
    have hdist : dist 0 μ ≤ r := mem_closedBall.mp hmem
    rw [dist_zero_left] at hdist
    exact hrμ.not_ge hdist
  refine ⟨r, hr, hrb.trans_le (min_le_right _ _), hd, fun z => ?_⟩
  have hz0 : (z : ℂ) ≠ 0 := fun hz => hd (hz ▸ sphere_subset_closedBall z.property)
  by_contra hnu
  have hspec : (z : ℂ) ∈ spectrum ℂ R := spectrum.mem_iff.mpr
    (by simpa only [Algebra.algebraMap_eq_smul_one] using hnu)
  exact hgood ⟨z, (hK.hasEigenvalue_iff_mem_spectrum hz0).mpr hspec,
    mem_sphere.mp z.property⟩

/-- A nonzero center admits a positive circle in the resolvent set that
excludes zero from the closed disk. -/
theorem exists_compact_resolvent_circle [SeparableSpace H]
    {R : H →L[ℂ] H} (hK : IsCompactOperator R) (hS : R.IsSymmetric)
    {μ : ℂ} (hμ : μ ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ (0 : ℂ) ∉ closedBall μ r ∧
      ∀ z : sphere μ r, IsUnit ((z : ℂ) • (1 : H →L[ℂ] H) - R) := by
  obtain ⟨r, hr, _, hz, hres⟩ :=
    exists_compact_resolvent_circleWithin hK hS hμ (zero_lt_one' ℝ)
  exact ⟨r, hr, hz, hres⟩

/-- A spectral cluster at a nonzero center in an analytic family. The nearby
projections retain the rank at the base point and fix every eigenvector
whose eigenvalue belongs to the open disk. -/
structure LocalSpectralCluster
    (𝕜 P : Type*) [RCLike 𝕜] [NormedAlgebra 𝕜 (H →L[ℂ] H)]
    [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    (R : P → (H →L[ℂ] H)) (t : P) (μ : ℂ) where
  radius : ℝ
  radius_pos : 0 < radius
  projection : P → (H →L[ℂ] H)
  analyticAt_projection : AnalyticAt 𝕜 projection t
  finiteDimensional_range : FiniteDimensional ℂ (projection t).range
  eventually_projection :
    ∀ᶠ s in nhds t,
      IsIdempotentElem (projection s) ∧
      Commute (projection s) (R s) ∧
      FiniteDimensional ℂ (projection s).range ∧
      Module.finrank ℂ (projection s).range = Module.finrank ℂ (projection t).range ∧
      ∀ ν ∈ ball μ radius, ∀ u : H, R s u = ν • u → projection s u = u
  eventually_outside_eigenvector :
    ∀ᶠ s in nhds t, ∀ ν : ℂ, radius < dist ν μ →
      ∀ u : H, R s u = ν • u → projection s u = 0
  eventually_isSelfAdjoint : ∀ᶠ s in nhds t, IsSelfAdjoint (projection s)

/-- Construct a constant-rank analytic cluster projection at a nonzero center,
with its radius smaller than the given positive upper bound. -/
def localSpectralClusterWithin [SeparableSpace H]
    {𝕜 : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 (H →L[ℂ] H)]
    [SMulCommClass 𝕜 ℂ (H →L[ℂ] H)]
    {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    {R : P → (H →L[ℂ] H)} {t : P} {μ : ℂ}
    (hR : AnalyticAt 𝕜 R t)
    (hK : ∀ᶠ s in nhds t, IsCompactOperator (R s))
    (hS : ∀ᶠ s in nhds t, (R s).IsSymmetric)
    (hμ : μ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    {C : LocalSpectralCluster 𝕜 P R t μ // C.radius < ε} := by
  classical
  let h := exists_compact_resolvent_circleWithin hK.self_of_nhds hS.self_of_nhds hμ hε
  let r := h.choose
  obtain ⟨hr, hrε, hzero, hres⟩ := h.choose_spec
  let F := fun s => rieszCircleIntegral μ r hr.le (R s)
  refine ⟨⟨r, hr, F, analyticAt_rieszCircleIntegral hr.le hR hres, ?_, ?_, ?_, ?_⟩, hrε⟩
  · exact finiteDimensional_rieszCircleIntegral_range hr.le hres hK.self_of_nhds
      hS.self_of_nhds hzero
  · filter_upwards [eventually_isUnit_circleResolventDenominator hR.continuousAt hres, hK, hS,
      eventually_finrank_rieszCircleIntegral hr.le hR hres hK hS hzero]
      with s hs hKs hSs hds
    refine ⟨rieszCircleIntegral_mul_self hr.le hs hKs hSs,
      rieszCircleIntegral_commute hr.le hs hKs hSs,
      finiteDimensional_rieszCircleIntegral_range hr.le hs hKs hSs hzero, hds, ?_⟩
    intro ν hν u hu
    have hν' : ν ∉ sphere μ r := fun ht =>
      (mem_ball.mp hν).ne (mem_sphere.mp ht)
    have hv := rieszCircleIntegral_apply_eigenvector hr.le hs hu hν'
    rw [if_pos (show ν ∈ ball μ h.choose from hν)] at hv
    exact hv
  · filter_upwards [eventually_isUnit_circleResolventDenominator hR.continuousAt hres] with s hs
    intro ν hν u hu
    have hν' : ν ∉ sphere μ r := fun ht => hν.ne (mem_sphere.mp ht).symm
    have hν'' : ν ∉ ball μ h.choose := fun ht => hν.not_gt (mem_ball.mp ht)
    have hv := rieszCircleIntegral_apply_eigenvector hr.le hs hu hν'
    rw [if_neg hν''] at hv
    exact hv
  · filter_upwards [eventually_isUnit_circleResolventDenominator hR.continuousAt hres, hK, hS]
      with s hs hKs hSs
    exact rieszCircleIntegral_isSelfAdjoint hr.le hs hKs hSs

/-- Construct a constant-rank analytic cluster projection at a nonzero center. -/
def localSpectralCluster [SeparableSpace H]
    {𝕜 : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 (H →L[ℂ] H)]
    [SMulCommClass 𝕜 ℂ (H →L[ℂ] H)]
    {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    {R : P → (H →L[ℂ] H)} {t : P} {μ : ℂ}
    (hR : AnalyticAt 𝕜 R t)
    (hK : ∀ᶠ s in nhds t, IsCompactOperator (R s))
    (hS : ∀ᶠ s in nhds t, (R s).IsSymmetric)
    (hμ : μ ≠ 0) :
    LocalSpectralCluster 𝕜 P R t μ :=
  (localSpectralClusterWithin hR hK hS hμ (zero_lt_one' ℝ)).val

end FlatBands
