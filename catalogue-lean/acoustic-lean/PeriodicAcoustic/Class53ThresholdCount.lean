import PeriodicAcoustic.Class53RetainedGapTransfer
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! A strict positive threshold has stable finite spectral multiplicity
under norm convergence of compact self-adjoint resolvents. -/

noncomputable section

open Filter Set
open scoped Topology

namespace PeriodicAcoustic.Class53

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The characteristic function of spectral values strictly above the threshold. -/
def thresholdStep (τ x : ℝ) : ℝ := if τ < x then 1 else 0

theorem thresholdStep_continuousAt {τ x : ℝ} (hx : x ≠ τ) :
    ContinuousAt (thresholdStep τ) x := by
  rcases lt_or_gt_of_ne hx with h | h
  · apply (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) x).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with y hy
    exact ite_eq_right (not_lt_of_ge hy.le)
  · apply (continuousAt_const : ContinuousAt (fun _ : ℝ => (1 : ℝ)) x).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with y hy
    exact ite_eq_left hy

/-- The spectral projection above a separated threshold. -/
def resolventThresholdProjection (τ : ℝ) (T : H →L[ℂ] H) : H →L[ℂ] H :=
  cfc (thresholdStep τ) T

/-- The dimension of the spectral subspace of resolvent values strictly
above the threshold. -/
def resolventThresholdCount (τ : ℝ) (T : H →L[ℂ] H) : ℕ :=
  Module.finrank ℂ (resolventThresholdProjection τ T).toLinearMap.range

theorem resolventThresholdProjection_mul_self (τ : ℝ) (T : H →L[ℂ] H)
    (hgap : τ ∉ spectrum ℝ T) :
    resolventThresholdProjection τ T * resolventThresholdProjection τ T =
      resolventThresholdProjection τ T := by
  have hc : ContinuousOn (thresholdStep τ) (spectrum ℝ T) := by
    intro x hx
    exact (thresholdStep_continuousAt (show x ≠ τ by rintro rfl; exact hgap hx)).continuousWithinAt
  unfold resolventThresholdProjection
  rw [← cfc_mul _ _ _ hc hc]
  apply cfc_congr
  intro x _
  by_cases h : τ < x <;> simp [thresholdStep, h]

theorem resolventThresholdProjection_isSelfAdjoint (τ : ℝ) (T : H →L[ℂ] H) :
    IsSelfAdjoint (resolventThresholdProjection τ T) :=
  cfc_predicate (thresholdStep τ) T

private theorem thresholdDiv_continuousAt {τ x : ℝ} (hτ : 0 < τ) (hx : x ≠ τ) :
    ContinuousAt (fun y => thresholdStep τ y / y) x := by
  by_cases h : x = 0
  · subst x
    apply (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) 0).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hτ] with y hy
    simp [thresholdStep, not_lt_of_ge hy.le]
  · exact (thresholdStep_continuousAt hx).div continuousAt_id h

theorem resolventThresholdProjection_isCompactOperator {τ : ℝ} (hτ : 0 < τ)
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (hcpt : IsCompactOperator T)
    (hgap : τ ∉ spectrum ℝ T) :
    IsCompactOperator (resolventThresholdProjection τ T) := by
  let g : ℝ → ℝ := fun y => thresholdStep τ y / y
  have hg : ContinuousOn g (spectrum ℝ T) := by
    intro x hx
    exact (thresholdDiv_continuousAt hτ (show x ≠ τ by rintro rfl; exact hgap hx)).continuousWithinAt
  have hfact : resolventThresholdProjection τ T = T * cfc g T := by
    unfold resolventThresholdProjection
    conv_rhs => enter [1]; rw [← cfc_id ℝ T hT]
    rw [← cfc_mul id g T continuousOn_id hg]
    apply cfc_congr
    intro x _
    by_cases hx : x = 0
    · simp [g, hx, thresholdStep, not_lt_of_ge hτ.le]
    · change thresholdStep τ x = x * (thresholdStep τ x / x)
      field_simp [hx]
  rw [hfact]
  exact hcpt.comp_clm _

omit [CompleteSpace H] in
private theorem range_eq_eigenspace_one (P : H →L[ℂ] H) (hP : P * P = P) :
    P.toLinearMap.range = Module.End.eigenspace P.toLinearMap 1 := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    apply Module.End.mem_eigenspace_iff.mpr
    change P (P y) = (1 : ℂ) • P y
    rw [one_smul]
    exact DFunLike.congr_fun hP y
  · intro hx
    exact ⟨x, by simpa only [one_smul] using Module.End.mem_eigenspace_iff.mp hx⟩

theorem resolventThresholdProjection_range_finiteDimensional {τ : ℝ} (hτ : 0 < τ)
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (hcpt : IsCompactOperator T)
    (hgap : τ ∉ spectrum ℝ T) :
    FiniteDimensional ℂ (resolventThresholdProjection τ T).toLinearMap.range := by
  rw [range_eq_eigenspace_one _ (resolventThresholdProjection_mul_self τ T hgap)]
  exact ContinuousLinearMap.finite_dimensional_eigenspace
    (resolventThresholdProjection_isCompactOperator hτ T hT hcpt hgap) 1 one_ne_zero

private def projectionRangeMap (P Q : H →L[ℂ] H) :
    P.toLinearMap.range →ₗ[ℂ] Q.toLinearMap.range where
  toFun x := ⟨Q x, ⟨x, rfl⟩⟩
  map_add' x y := Subtype.ext (Q.map_add x y)
  map_smul' c x := Subtype.ext (Q.map_smul c x)

omit [CompleteSpace H] in
private theorem projectionRangeMap_injective (P Q : H →L[ℂ] H) (hP : P * P = P)
    (hclose : ‖P - Q‖ < 1) : Function.Injective (projectionRangeMap P Q) := by
  apply (injective_iff_map_eq_zero (projectionRangeMap P Q)).mpr
  intro x hx
  have hQx : Q x = 0 := congrArg Subtype.val hx
  have hPx : P x = x := by
    obtain ⟨y, hy⟩ := x.property
    change P y = (x : H) at hy
    rw [← hy]
    exact DFunLike.congr_fun hP y
  have hbound : ‖(x : H)‖ ≤ ‖P - Q‖ * ‖(x : H)‖ := by
    have h := (P - Q).le_opNorm (x : H)
    rwa [sub_apply, hPx, hQx, sub_zero] at h
  apply Subtype.ext
  change (x : H) = 0
  by_contra hne
  have hh := mul_lt_mul_of_pos_right hclose (norm_pos_iff.mpr hne)
  rw [one_mul] at hh
  exact (not_lt_of_ge hbound) hh

omit [CompleteSpace H] in
theorem projection_finrank_eq_of_norm_sub_lt_one (P Q : H →L[ℂ] H)
    (hP : P * P = P) (hQ : Q * Q = Q)
    [FiniteDimensional ℂ P.toLinearMap.range] [FiniteDimensional ℂ Q.toLinearMap.range]
    (hclose : ‖P - Q‖ < 1) :
    Module.finrank ℂ P.toLinearMap.range = Module.finrank ℂ Q.toLinearMap.range := by
  apply le_antisymm
  · exact LinearMap.finrank_le_finrank_of_injective (projectionRangeMap_injective P Q hP hclose)
  · exact LinearMap.finrank_le_finrank_of_injective
      (projectionRangeMap_injective Q P hQ (by rwa [norm_sub_rev]))

variable [Nontrivial H]

private theorem exists_common_compact_spectrum_without_threshold
    {ι : Type*} {l : Filter ι} {T : ι → H →L[ℂ] H} {T₀ : H →L[ℂ] H}
    (hNorm : Tendsto T l (𝓝 T₀)) {τ : ℝ} (hgap : τ ∉ spectrum ℝ T₀) :
    ∃ K : Set ℝ, IsCompact K ∧ τ ∉ K ∧ spectrum ℝ T₀ ⊆ K ∧
      ∀ᶠ i in l, spectrum ℝ (T i) ⊆ K := by
  let g (p : (H →L[ℂ] H) × ℝ) : H →L[ℂ] H := p.2 • (1 : H →L[ℂ] H) - p.1
  have hg : Continuous g := (continuous_snd.smul continuous_const).sub continuous_fst
  have hopen : IsOpen (g ⁻¹' {A | IsUnit A}) := Units.isOpen.preimage hg
  have hu : (T₀, τ) ∈ g ⁻¹' {A | IsUnit A} := by
    change IsUnit (τ • (1 : H →L[ℂ] H) - T₀)
    rw [← Algebra.algebraMap_eq_smul_one]
    exact spectrum.notMem_iff.mp hgap
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen (T₀, τ) hu
  let M := ‖T₀‖ + 1
  let K : Set ℝ := Icc (-M) M ∩ {x | δ ≤ |x - τ|}
  have hK : IsCompact K := isCompact_Icc.inter_right
    (isClosed_le continuous_const (continuous_abs.comp (continuous_id.sub continuous_const)))
  have hτK : τ ∉ K := by
    intro h
    have hbad := h.2
    change δ ≤ |τ - τ| at hbad
    simp only [sub_self, abs_zero] at hbad
    exact (not_le_of_gt hδ) hbad
  have hspec (S : H →L[ℂ] H) (hnear : dist S T₀ < min 1 δ) : spectrum ℝ S ⊆ K := by
    intro x hx
    have hSnorm : ‖S‖ ≤ M := by
      have hsmall : ‖S - T₀‖ < 1 := by
        rw [← dist_eq_norm]
        exact hnear.trans_le (min_le_left _ _)
      calc
        ‖S‖ = ‖S - T₀ + T₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖S - T₀‖ + ‖T₀‖ := norm_add_le _ _
        _ ≤ M := by dsimp [M]; linarith only [hsmall]
    have hbound : |x| ≤ M := by
      rw [← Real.norm_eq_abs]
      exact (spectrum.norm_le_norm_of_mem hx).trans hSnorm
    refine ⟨abs_le.mp hbound, ?_⟩
    change δ ≤ |x - τ|
    apply le_of_not_gt
    intro hdist
    have hp : (S, x) ∈ Metric.ball (T₀, τ) δ := by
      change max (dist S T₀) (dist x τ) < δ
      exact max_lt (hnear.trans_le (min_le_right _ _)) (by simpa only [Real.dist_eq] using hdist)
    have hu' : IsUnit (x • (1 : H →L[ℂ] H) - S) := hball hp
    rw [← Algebra.algebraMap_eq_smul_one] at hu'
    exact (spectrum.notMem_iff.mpr hu') hx
  have hnear := Metric.tendsto_nhds.mp hNorm (min 1 δ) (lt_min zero_lt_one hδ)
  refine ⟨K, hK, hτK, hspec T₀ (by simpa only [dist_self] using lt_min zero_lt_one hδ), ?_⟩
  exact hnear.mono fun i hi => hspec (T i) hi

/-- Operator-norm convergence preserves the rank of the spectral
projection above a strict positive threshold. -/
theorem eventually_resolventThresholdCount_eq
    {ι : Type*} {l : Filter ι} {T : ι → H →L[ℂ] H} {T₀ : H →L[ℂ] H}
    (hNorm : Tendsto T l (𝓝 T₀))
    (hSelf : ∀ᶠ i in l, IsSelfAdjoint (T i)) (hSelf₀ : IsSelfAdjoint T₀)
    (hCompact : ∀ᶠ i in l, IsCompactOperator (T i)) (hCompact₀ : IsCompactOperator T₀)
    {τ : ℝ} (hτ : 0 < τ) (hgap : τ ∉ spectrum ℝ T₀) :
    ∀ᶠ i in l, resolventThresholdCount τ (T i) = resolventThresholdCount τ T₀ := by
  obtain ⟨K, hK, hτK, hSpec₀, hSpec⟩ := exists_common_compact_spectrum_without_threshold hNorm hgap
  have hcont : ContinuousOn (thresholdStep τ) K := by
    intro x hx
    exact (thresholdStep_continuousAt (show x ≠ τ by rintro rfl; exact hτK hx)).continuousWithinAt
  have hProj : Tendsto (fun i => resolventThresholdProjection τ (T i)) l
      (𝓝 (resolventThresholdProjection τ T₀)) :=
    hNorm.cfc hK (thresholdStep τ) hSpec hSelf hSpec₀ hSelf₀ hcont
  have hnear := Metric.tendsto_nhds.mp hProj 1 zero_lt_one
  have := resolventThresholdProjection_range_finiteDimensional hτ T₀ hSelf₀ hCompact₀ hgap
  filter_upwards [hnear, hSpec, hSelf, hCompact] with i hi hSi hTi hKi
  have hgi : τ ∉ spectrum ℝ (T i) := fun h => hτK (hSi h)
  have := resolventThresholdProjection_range_finiteDimensional hτ (T i) hTi hKi hgi
  exact projection_finrank_eq_of_norm_sub_lt_one _ _
    (resolventThresholdProjection_mul_self τ (T i) hgi)
    (resolventThresholdProjection_mul_self τ T₀ hgap) (by simpa only [dist_eq_norm] using hi)

end PeriodicAcoustic.Class53
