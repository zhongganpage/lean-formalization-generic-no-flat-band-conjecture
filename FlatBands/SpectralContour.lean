import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Units

/-!
# Analyticity of the Riesz contour integral

The resolvent on a fixed circle is inverted in the Banach algebra of
continuous maps on that circle. Integrating against the circle differential
is a continuous linear map on this algebra.
-/

open scoped Real
open Metric

noncomputable section

namespace FlatBands

local instance circleCompactSpace (c : ℂ) (r : ℝ) : CompactSpace (sphere c r) :=
  isCompact_iff_compactSpace.mp (isCompact_sphere c r)

section Integration

variable {B : Type*} [NormedAddCommGroup B]
variable {c : ℂ} {r : ℝ}

/-- The contour integral depends only on the values of its integrand on the circle. -/
def circleExtension (f : C(sphere c r, B)) (z : ℂ) : B := by
  classical
  exact if hz : z ∈ sphere c r then f ⟨z, hz⟩ else 0

@[simp]
theorem circleExtension_of_mem (f : C(sphere c r, B)) {z : ℂ} (hz : z ∈ sphere c r) :
    circleExtension f z = f ⟨z, hz⟩ := dif_pos hz

theorem circleExtension_continuousOn (f : C(sphere c r, B)) :
    ContinuousOn (circleExtension f) (sphere c r) := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert f.continuous using 1
  ext z
  exact circleExtension_of_mem f z.property

variable [NormedSpace ℂ B]

/-- Integration over a fixed circle, normalized by the factor `(2πi)⁻¹`. -/
def normalizedCircleIntegralCLM (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 B]
    [SMulCommClass 𝕜 ℂ B] (c : ℂ) (r : ℝ) (hr : 0 ≤ r) :
    C(sphere c r, B) →L[𝕜] B :=
  LinearMap.mkContinuous
    { toFun := fun f => (2 * π * Complex.I : ℂ)⁻¹ • circleIntegral (circleExtension f) c r
      map_add' := by
        intro f g
        have h : circleExtension (f + g) = fun z => circleExtension f z + circleExtension g z := by
          funext z
          by_cases hz : z ∈ sphere c r
          · simp only [circleExtension, dif_pos hz, ContinuousMap.add_apply]
          · simp only [circleExtension, dif_neg hz, add_zero]
        rw [h, circleIntegral.integral_add
          ((circleExtension_continuousOn f).circleIntegrable hr)
          ((circleExtension_continuousOn g).circleIntegrable hr), smul_add]
      map_smul' := by
        intro a f
        have h : circleExtension (a • f) = fun z => a • circleExtension f z := by
          funext z
          by_cases hz : z ∈ sphere c r
          · simp only [circleExtension, dif_pos hz, ContinuousMap.smul_apply]
          · simp only [circleExtension, dif_neg hz, smul_zero]
        rw [h, circleIntegral.integral_smul, RingHom.id_apply]
        exact (smul_comm a (2 * π * Complex.I : ℂ)⁻¹ _).symm }
    r
    (fun f => circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr
      (by
        intro z hz
        rw [circleExtension_of_mem f hz]
        exact f.norm_coe_le_norm ⟨z, hz⟩))

@[simp]
theorem normalizedCircleIntegralCLM_apply
    (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 B] [SMulCommClass 𝕜 ℂ B]
    (hr : 0 ≤ r) (f : C(sphere c r, B)) :
    normalizedCircleIntegralCLM 𝕜 c r hr f =
      (2 * π * Complex.I : ℂ)⁻¹ • circleIntegral (circleExtension f) c r := rfl

private theorem circleIntegral_sub_inv_eq_zero
    (hr : 0 ≤ r) {μ : ℂ} (hμ : μ ∉ closedBall c r) :
    circleIntegral (fun z => (z - μ)⁻¹) c r = 0 := by
  have hd : DifferentiableOn ℂ (fun z : ℂ => (z - μ)⁻¹) (closure (ball c r)) := by
    intro z hz
    have hne : z - μ ≠ 0 := sub_ne_zero.mpr (fun heq =>
      hμ (heq ▸ closure_ball_subset_closedBall hz))
    exact ((differentiableAt_id.sub_const μ).inv hne).differentiableWithinAt
  exact hd.diffContOnCl.circleIntegral_eq_zero hr

private theorem map_circleIntegral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [CompleteSpace B] (L : B →L[ℂ] E) {f : ℂ → B} (hf : CircleIntegrable f c r) :
    L (circleIntegral f c r) = circleIntegral (fun z => L (f z)) c r := by
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  unfold circleIntegral
  rw [← L.intervalIntegral_comp_comm hf.out]
  congr 1
  funext t
  rw [map_smul]

end Integration

section Resolvent

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
variable {𝕜 : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 B]

private def constantCircleCLM (c : ℂ) (r : ℝ) : B →L[𝕜] C(sphere c r, B) :=
  LinearMap.mkContinuous
    { toFun := ContinuousMap.const (sphere c r)
      map_add' := by intro a b; ext z; rfl
      map_smul' := by intro a b; ext z; rfl }
    1
    (fun b => by
      rw [one_mul]
      exact ((ContinuousMap.const (sphere c r) b).norm_le (norm_nonneg b)).2
        (fun _ => le_rfl))

/-- The pointwise resolvent denominator on the circle. -/
def circleResolventDenominator (c : ℂ) (r : ℝ) (a : B) : C(sphere c r, B) :=
  ⟨fun z => (z : ℂ) • (1 : B) - a,
    (continuous_subtype_val.smul continuous_const).sub continuous_const⟩

@[simp]
theorem circleResolventDenominator_apply (c : ℂ) (r : ℝ) (a : B) (z : sphere c r) :
    circleResolventDenominator c r a z = (z : ℂ) • (1 : B) - a := rfl

/-- The Riesz contour integral defined using Banach algebra inversion on the circle. -/
def rieszCircleIntegral (c : ℂ) (r : ℝ) (hr : 0 ≤ r)
    (a : B) : B :=
  normalizedCircleIntegralCLM ℂ c r hr (Ring.inverse (circleResolventDenominator c r a))

variable [CompleteSpace B]

theorem isUnit_circleResolventDenominator {c : ℂ} {r : ℝ} {a : B}
    (h : ∀ z : sphere c r, IsUnit ((z : ℂ) • (1 : B) - a)) :
    IsUnit (circleResolventDenominator c r a) :=
  (ContinuousMap.isUnit_iff_forall_isUnit _).2 h

/-- A circle that lies in the resolvent set stays there locally under
continuous perturbations in operator norm. -/
theorem eventually_isUnit_circleResolventDenominator
    {P : Type*} [TopologicalSpace P] {c : ℂ} {r : ℝ} {R : P → B} {t : P}
    (hR : ContinuousAt R t)
    (h : ∀ z : sphere c r, IsUnit ((z : ℂ) • (1 : B) - R t)) :
    ∀ᶠ s in nhds t, ∀ z : sphere c r, IsUnit ((z : ℂ) • (1 : B) - R s) := by
  have hcont : ContinuousAt (fun s => circleResolventDenominator c r (R s)) t := by
    have hlin := (constantCircleCLM (𝕜 := ℂ) c r).continuous.continuousAt.comp hR
    have hsub :=
      (continuousAt_const (y := circleResolventDenominator c r (0 : B)) (x := t)).sub hlin
    convert hsub using 1
    ext s z
    simp [constantCircleCLM]
  have hu : IsUnit (circleResolventDenominator c r (R t)) :=
    isUnit_circleResolventDenominator h
  have hmem : {f : C(sphere c r, B) | IsUnit f} ∈
      nhds (circleResolventDenominator c r (R t)) :=
    Units.isOpen.mem_nhds hu
  filter_upwards [hcont hmem] with s hs
  exact (ContinuousMap.isUnit_iff_forall_isUnit _).mp hs

/-- If the circle is in the resolvent set at the parameter under consideration,
the normalized integral of the resolvent is analytic there. The same proof
works for complex analytic and real analytic parameter families. -/
theorem analyticAt_rieszCircleIntegral [SMulCommClass 𝕜 ℂ B]
    {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    {c : ℂ} {r : ℝ} (hr : 0 ≤ r) {R : P → B} {t : P}
    (hR : AnalyticAt 𝕜 R t)
    (h : ∀ z : sphere c r, IsUnit ((z : ℂ) • (1 : B) - R t)) :
    AnalyticAt 𝕜 (fun s => rieszCircleIntegral c r hr (R s)) t := by
  have hden : AnalyticAt 𝕜 (fun s => circleResolventDenominator c r (R s)) t := by
    have hconst : AnalyticAt 𝕜 (fun _ : P => circleResolventDenominator c r (0 : B)) t :=
      analyticAt_const
    have hC := (constantCircleCLM (𝕜 := 𝕜) c r).analyticAt (R t)
    have hR' : AnalyticAt 𝕜 (fun s => constantCircleCLM (𝕜 := 𝕜) c r (R s)) t :=
      hC.fun_comp hR
    have hsub := hconst.sub hR'
    convert hsub using 1
    ext s z
    simp [constantCircleCLM]
  have hu := isUnit_circleResolventDenominator h
  have hinv : AnalyticAt 𝕜 Ring.inverse (circleResolventDenominator c r (R t)) := by
    simpa only [IsUnit.unit_spec] using (analyticAt_inverse (𝕜 := 𝕜) hu.unit)
  have hinvR : AnalyticAt 𝕜
      (fun s => Ring.inverse (circleResolventDenominator c r (R s))) t :=
    hinv.fun_comp (f := fun s : P => circleResolventDenominator c r (R s)) hden
  have hI := (normalizedCircleIntegralCLM 𝕜 c r hr).analyticAt
    (Ring.inverse (circleResolventDenominator c r (R t)))
  exact hI.fun_comp (f := fun s : P => Ring.inverse (circleResolventDenominator c r (R s))) hinvR

/-- If the closed disk excludes zero, the contour integral factors through the
operator. For a compact operator this makes the contour integral compact. -/
theorem rieszCircleIntegral_exists_factor {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    {a : B} (h : ∀ z : sphere c r, IsUnit ((z : ℂ) • (1 : B) - a))
    (hzero : (0 : ℂ) ∉ closedBall c r) :
    ∃ q : B, rieszCircleIntegral c r hr a = a * q := by
  let F := circleResolventDenominator c r a
  let G := Ring.inverse F
  have hF : IsUnit F := isUnit_circleResolventDenominator h
  have hne (z : sphere c r) : (z : ℂ) ≠ 0 := by
    intro hz
    exact hzero (hz ▸ sphere_subset_closedBall z.property)
  let W : C(sphere c r, B) :=
    ⟨fun z => (z : ℂ)⁻¹ • G z, (continuous_subtype_val.inv₀ hne).smul G.continuous⟩
  let L := ContinuousLinearMap.mulLeftRight ℂ B a 1
  have hL (b : B) : L b = a * b := by
    simp [L, ContinuousLinearMap.mulLeftRight_apply]
  have hpoint (z : sphere c r) : G z = (z : ℂ)⁻¹ • (1 : B) + L (W z) := by
    have hprod : F z * G z = 1 :=
      ContinuousMap.congr_fun (Ring.mul_inverse_cancel F hF) z
    have hz : (z : ℂ) • G z = 1 + a * G z := by
      apply sub_eq_iff_eq_add.mp
      simpa only [F, circleResolventDenominator_apply, sub_mul, smul_mul_assoc, one_mul]
        using hprod
    calc
      G z = (z : ℂ)⁻¹ • ((z : ℂ) • G z) := by
        rw [smul_smul, inv_mul_cancel₀ (hne z), one_smul]
      _ = (z : ℂ)⁻¹ • (1 : B) + L (W z) := by
        rw [hz, smul_add, hL]
        change (z : ℂ)⁻¹ • (1 : B) + (z : ℂ)⁻¹ • (a * G z) =
          (z : ℂ)⁻¹ • (1 : B) + a * ((z : ℂ)⁻¹ • G z)
        rw [mul_smul_comm]
  have hcongr : circleIntegral (circleExtension G) c r =
      circleIntegral (fun z => z⁻¹ • (1 : B) + L (circleExtension W z)) c r :=
    circleIntegral.integral_congr hr (fun z hz => by
      rw [circleExtension_of_mem G hz, circleExtension_of_mem W hz]
      exact hpoint ⟨z, hz⟩)
  have hscalar : circleIntegral (fun z : ℂ => z⁻¹) c r = 0 := by
    simpa only [sub_zero] using circleIntegral_sub_inv_eq_zero hr hzero
  have hcontScalar : ContinuousOn (fun z : ℂ => z⁻¹ • (1 : B)) (sphere c r) :=
    (continuousOn_id.inv₀ (fun z hz => hne ⟨z, hz⟩)).smul continuousOn_const
  have hcontW : ContinuousOn (fun z => L (circleExtension W z)) (sphere c r) :=
    L.continuous.comp_continuousOn (circleExtension_continuousOn W)
  have hW := (circleExtension_continuousOn W).circleIntegrable hr
  refine ⟨normalizedCircleIntegralCLM ℂ c r hr W, ?_⟩
  unfold rieszCircleIntegral
  rw [normalizedCircleIntegralCLM_apply, normalizedCircleIntegralCLM_apply, hcongr,
    circleIntegral.integral_add (hcontScalar.circleIntegrable hr) (hcontW.circleIntegrable hr),
    circleIntegral.integral_smul_const, hscalar, zero_smul, zero_add, ← map_circleIntegral L hW,
    ← map_smul, hL]

end Resolvent

section Eigenvectors

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

open scoped Classical in
/-- The contour integral acts as the identity on eigenvectors whose eigenvalues
are inside the circle and as zero on eigenvectors whose eigenvalues are outside. -/
theorem rieszCircleIntegral_apply_eigenvector {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    {R : H →L[ℂ] H} (h : ∀ z : sphere c r, IsUnit ((z : ℂ) • (1 : H →L[ℂ] H) - R))
    {μ : ℂ} {u : H} (hu : R u = μ • u) (hμ : μ ∉ sphere c r) :
    rieszCircleIntegral c r hr R u = if μ ∈ ball c r then u else 0 := by
  let F := circleResolventDenominator c r R
  let G := Ring.inverse F
  have hF : IsUnit F := isUnit_circleResolventDenominator h
  have hprod (z : sphere c r) : G z * F z = 1 :=
    ContinuousMap.congr_fun (Ring.inverse_mul_cancel F hF) z
  have hpoint (z : sphere c r) : G z u = ((z : ℂ) - μ)⁻¹ • u := by
    have hz : (z : ℂ) - μ ≠ 0 :=
      sub_ne_zero.mpr (fun heq => hμ (heq ▸ z.property))
    have hFu : F z u = ((z : ℂ) - μ) • u := by
      simp [F, hu, sub_smul]
    have hv : F z (((z : ℂ) - μ)⁻¹ • u) = u := by
      rw [map_smul, hFu, smul_smul, inv_mul_cancel₀ hz, one_smul]
    calc
      G z u = G z (F z (((z : ℂ) - μ)⁻¹ • u)) := congrArg (G z) hv.symm
      _ = (G z * F z) (((z : ℂ) - μ)⁻¹ • u) := rfl
      _ = ((z : ℂ) - μ)⁻¹ • u := by rw [hprod]; rfl
  have hcir := (circleExtension_continuousOn G).circleIntegrable hr
  have hmap :
      circleIntegral (circleExtension G) c r u =
        circleIntegral (fun z => circleExtension G z u) c r := by
    unfold circleIntegral
    simpa only [smul_apply] using
      (ContinuousLinearMap.intervalIntegral_apply hcir.out u)
  have hcongr : circleIntegral (fun z => circleExtension G z u) c r =
      circleIntegral (fun z => (z - μ)⁻¹ • u) c r :=
    circleIntegral.integral_congr hr (fun z hz => by
      rw [circleExtension_of_mem G hz]
      exact hpoint ⟨z, hz⟩)
  unfold rieszCircleIntegral
  rw [normalizedCircleIntegralCLM_apply, smul_apply, hmap, hcongr,
    circleIntegral.integral_smul_const]
  by_cases hin : μ ∈ ball c r
  · rw [if_pos hin, circleIntegral.integral_sub_inv_of_mem_ball hin, smul_smul,
      inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_smul]
  · have hout : μ ∉ closedBall c r := by
      intro hc
      rcases lt_or_eq_of_le (mem_closedBall.mp hc) with hlt | heq
      · exact hin (mem_ball.mpr hlt)
      · exact hμ (mem_sphere.mpr heq)
    rw [if_neg hin, circleIntegral_sub_inv_eq_zero hr hout, zero_smul, smul_zero]

end Eigenvectors

section Projection

open Module.End
open scoped Classical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {c : ℂ} {r : ℝ} {R : H →L[ℂ] H}

private theorem rieszCircleIntegral_apply_of_mem_eigenspace (hr : 0 ≤ r)
    (h : ∀ z : sphere c r, IsUnit ((z : ℂ) • (1 : H →L[ℂ] H) - R))
    {μ : ℂ} {u : H} (hu : u ∈ eigenspace R.toLinearMap μ) :
    rieszCircleIntegral c r hr R u = if μ ∈ ball c r then u else 0 := by
  by_cases hμ : μ ∈ sphere c r
  · let A := μ • (1 : H →L[ℂ] H) - R
    have hA : IsUnit A := h ⟨μ, hμ⟩
    have hu' : R u = μ • u := mem_eigenspace_iff.mp hu
    have hzero : A u = 0 := by simp [A, hu']
    have hcancel := congrArg (fun T : H →L[ℂ] H => T u) (Ring.inverse_mul_cancel A hA)
    change Ring.inverse A (A u) = u at hcancel
    have hu0 : u = 0 := by simpa only [hzero, map_zero] using hcancel.symm
    simp [hu0]
  · exact rieszCircleIntegral_apply_eigenvector hr h (mem_eigenspace_iff.mp hu) hμ

private theorem dense_span_eigenspaces
    (hK : IsCompactOperator R) (hS : R.IsSymmetric) :
    Dense (Submodule.span ℂ (⋃ μ, (eigenspace R.toLinearMap μ : Set H)) : Set H) := by
  rw [Submodule.span_iUnion]
  simp only [Submodule.span_eq]
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  apply Submodule.orthogonal_eq_bot_iff.mp
  rw [Submodule.orthogonal_closure]
  exact ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hK hS

/-- The contour selects the orthogonal projection onto the closed span of
the eigenspaces with eigenvalues in the disk. -/
theorem rieszCircleIntegral_eq_starProjection (hr : 0 ≤ r)
    (h : ∀ z : sphere c r, IsUnit ((z : ℂ) • (1 : H →L[ℂ] H) - R))
    (hK : IsCompactOperator R) (hS : R.IsSymmetric) :
    rieszCircleIntegral c r hr R =
      (((⨆ μ : ball c r, eigenspace R.toLinearMap (μ : ℂ)) : Submodule ℂ H).topologicalClosure).starProjection := by
  let K₀ : Submodule ℂ H := ⨆ μ : ball c r, eigenspace R.toLinearMap (μ : ℂ)
  let K := K₀.topologicalClosure
  refine ContinuousLinearMap.ext_on (dense_span_eigenspaces hK hS) ?_
  intro u hu
  obtain ⟨μ, hu⟩ := Set.mem_iUnion.mp hu
  change rieszCircleIntegral c r hr R u = K.starProjection u
  rw [rieszCircleIntegral_apply_of_mem_eigenspace hr h hu]
  by_cases hin : μ ∈ ball c r
  · rw [if_pos hin]
    apply (Submodule.starProjection_eq_self_iff.mpr _).symm
    exact K₀.le_topologicalClosure (le_iSup (fun z : ball c r => eigenspace R.toLinearMap (z : ℂ))
      ⟨μ, hin⟩ hu)
  · rw [if_neg hin]
    apply ((Submodule.starProjection_apply_eq_zero_iff (K := K)).mpr _).symm
    change u ∈ K₀.topologicalClosureᗮ
    rw [Submodule.orthogonal_closure, ← Submodule.iInf_orthogonal, Submodule.mem_iInf]
    intro ν
    apply (Submodule.mem_orthogonal _ _).mpr
    intro v hv
    have hne : (ν : ℂ) ≠ μ := fun heq => hin (heq ▸ ν.property)
    exact hS.orthogonalFamily_eigenspaces hne ⟨v, hv⟩ ⟨u, hu⟩

/-- The contour projection of a compact self-adjoint operator is self-adjoint. -/
theorem rieszCircleIntegral_isSelfAdjoint (hr : 0 ≤ r)
    (h : ∀ z : sphere c r, IsUnit ((z : ℂ) • (1 : H →L[ℂ] H) - R))
    (hK : IsCompactOperator R) (hS : R.IsSymmetric) :
    IsSelfAdjoint (rieszCircleIntegral c r hr R) := by
  rw [rieszCircleIntegral_eq_starProjection hr h hK hS]
  exact isSelfAdjoint_starProjection _

/-- For a compact self-adjoint operator the Riesz contour integral is idempotent. -/
theorem rieszCircleIntegral_mul_self (hr : 0 ≤ r)
    (h : ∀ z : sphere c r, IsUnit ((z : ℂ) • (1 : H →L[ℂ] H) - R))
    (hK : IsCompactOperator R) (hS : R.IsSymmetric) :
    rieszCircleIntegral c r hr R * rieszCircleIntegral c r hr R =
      rieszCircleIntegral c r hr R := by
  refine ContinuousLinearMap.ext_on (dense_span_eigenspaces hK hS) ?_
  intro u hu
  obtain ⟨μ, hu⟩ := Set.mem_iUnion.mp hu
  have hPu := rieszCircleIntegral_apply_of_mem_eigenspace hr h hu
  change rieszCircleIntegral c r hr R (rieszCircleIntegral c r hr R u) =
    rieszCircleIntegral c r hr R u
  by_cases hin : μ ∈ ball c r
  · rw [if_pos hin] at hPu
    simp only [hPu]
  · rw [if_neg hin] at hPu
    simp [hPu]

/-- The contour spectral projection commutes with the compact self-adjoint operator. -/
theorem rieszCircleIntegral_commute (hr : 0 ≤ r)
    (h : ∀ z : sphere c r, IsUnit ((z : ℂ) • (1 : H →L[ℂ] H) - R))
    (hK : IsCompactOperator R) (hS : R.IsSymmetric) :
    Commute (rieszCircleIntegral c r hr R) R := by
  refine ContinuousLinearMap.ext_on (dense_span_eigenspaces hK hS) ?_
  intro u hu
  obtain ⟨μ, hu⟩ := Set.mem_iUnion.mp hu
  have hRu : R u = μ • u := mem_eigenspace_iff.mp hu
  have hPu := rieszCircleIntegral_apply_of_mem_eigenspace hr h hu
  change rieszCircleIntegral c r hr R (R u) = R (rieszCircleIntegral c r hr R u)
  rw [hRu, map_smul]
  by_cases hin : μ ∈ ball c r
  · rw [if_pos hin] at hPu
    rw [hPu, hRu]
  · rw [if_neg hin] at hPu
    simp [hPu]

/-- The range selected by the contour is an invariant subspace of the operator. -/
theorem rieszCircleIntegral_range_invariant (hr : 0 ≤ r)
    (h : ∀ z : sphere c r, IsUnit ((z : ℂ) • (1 : H →L[ℂ] H) - R))
    (hK : IsCompactOperator R) (hS : R.IsSymmetric) {u : H}
    (hu : u ∈ LinearMap.range (rieszCircleIntegral c r hr R).toLinearMap) :
    R u ∈ LinearMap.range (rieszCircleIntegral c r hr R).toLinearMap := by
  obtain ⟨v, rfl⟩ := hu
  refine ⟨R v, ?_⟩
  exact congrArg (fun T : H →L[ℂ] H => T v) (rieszCircleIntegral_commute hr h hK hS).eq

/-- A contour around a nonzero part of the spectrum of a compact self-adjoint
operator selects a finite dimensional subspace. -/
theorem finiteDimensional_rieszCircleIntegral_range (hr : 0 ≤ r)
    (h : ∀ z : sphere c r, IsUnit ((z : ℂ) • (1 : H →L[ℂ] H) - R))
    (hK : IsCompactOperator R) (hS : R.IsSymmetric)
    (hzero : (0 : ℂ) ∉ closedBall c r) :
    FiniteDimensional ℂ (rieszCircleIntegral c r hr R).range := by
  let P := rieszCircleIntegral c r hr R
  obtain ⟨Q, hQ⟩ := rieszCircleIntegral_exists_factor hr h hzero
  have hP : IsCompactOperator P := by
    rw [show P = R * Q from hQ]
    exact hK.comp_clm Q
  have hIdem : IsIdempotentElem P := rieszCircleIntegral_mul_self hr h hK hS
  have hClosed := ContinuousLinearMap.IsIdempotentElem.isClosed_range hIdem
  have hPres : ∀ v ∈ P.range, P.toLinearMap v ∈ P.range := fun v _ => ⟨v, rfl⟩
  have hcomp := (show IsCompactOperator P.toLinearMap from hP).restrict hPres hClosed
  have hId : ⇑(P.toLinearMap.restrict hPres) = id := by
    funext v
    apply Subtype.ext
    obtain ⟨w, hw⟩ := v.property
    change P (v : H) = (v : H)
    rw [← hw]
    exact congrArg (fun A : H →L[ℂ] H => A w) hIdem
  rw [hId] at hcomp
  exact FiniteDimensional.of_isCompactOperator_id hcomp

end Projection

section RankStability

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

private def projectionRangeMap (P Q : H →L[ℂ] H) : P.range →ₗ[ℂ] Q.range :=
  (Q.toLinearMap.codRestrict Q.range (fun u => ⟨u, rfl⟩)).comp P.range.subtype

private theorem injective_projectionRangeMap_of_norm_sub_lt_one
    {P Q : H →L[ℂ] H} (hP : IsIdempotentElem P) (hPQ : ‖P - Q‖ < 1) :
    Function.Injective (projectionRangeMap P Q) := by
  refine LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff _).mpr ?_)
  intro u hu
  have hQu : Q (u : H) = 0 := congrArg Subtype.val hu
  have hPu : P (u : H) = (u : H) := by
    obtain ⟨v, hv⟩ := u.property
    rw [← hv]
    exact congrArg (fun T : H →L[ℂ] H => T v) hP
  have hnorm : ‖(u : H)‖ ≤ ‖P - Q‖ * ‖(u : H)‖ := by
    simpa only [sub_apply, hPu, hQu, sub_zero] using
      (P - Q).le_opNorm (u : H)
  apply Subtype.ext
  change (u : H) = 0
  by_contra hne
  have hpos : 0 < ‖(u : H)‖ := norm_pos_iff.mpr hne
  nlinarith only [hnorm, mul_pos (sub_pos.mpr hPQ) hpos]

/-- Two finite-rank projections at operator norm distance less than one
have ranges of the same dimension. -/
theorem finrank_range_eq_of_norm_sub_lt_one
    {P Q : H →L[ℂ] H} [FiniteDimensional ℂ P.range] [FiniteDimensional ℂ Q.range]
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQ : ‖P - Q‖ < 1) :
    Module.finrank ℂ P.range = Module.finrank ℂ Q.range := by
  apply le_antisymm
  · exact LinearMap.finrank_le_finrank_of_injective
      (injective_projectionRangeMap_of_norm_sub_lt_one hP hPQ)
  · exact LinearMap.finrank_le_finrank_of_injective
      (injective_projectionRangeMap_of_norm_sub_lt_one hQ (by rwa [norm_sub_rev]))

end RankStability

/-- In an analytic family of compact self-adjoint operators, the finite rank
of a contour projection away from zero is locally constant. -/
theorem eventually_finrank_rieszCircleIntegral
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {𝕜 : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 (H →L[ℂ] H)]
    [SMulCommClass 𝕜 ℂ (H →L[ℂ] H)]
    {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    {c : ℂ} {r : ℝ} (hr : 0 ≤ r) {R : P → (H →L[ℂ] H)} {t : P}
    (hR : AnalyticAt 𝕜 R t)
    (h : ∀ z : sphere c r, IsUnit ((z : ℂ) • (1 : H →L[ℂ] H) - R t))
    (hK : ∀ᶠ s in nhds t, IsCompactOperator (R s))
    (hS : ∀ᶠ s in nhds t, (R s).IsSymmetric)
    (hzero : (0 : ℂ) ∉ closedBall c r) :
    ∀ᶠ s in nhds t, Module.finrank ℂ (rieszCircleIntegral c r hr (R s)).range =
      Module.finrank ℂ (rieszCircleIntegral c r hr (R t)).range := by
  let F := fun s => rieszCircleIntegral c r hr (R s)
  have hF : ContinuousAt F t := (analyticAt_rieszCircleIntegral hr hR h).continuousAt
  have hn : ∀ᶠ s in nhds t, ‖F s - F t‖ < 1 := by
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp hF 1 zero_lt_one
  let _ : FiniteDimensional ℂ (F t).range :=
    finiteDimensional_rieszCircleIntegral_range hr h hK.self_of_nhds hS.self_of_nhds hzero
  have ht : IsIdempotentElem (F t) :=
    rieszCircleIntegral_mul_self hr h hK.self_of_nhds hS.self_of_nhds
  filter_upwards [eventually_isUnit_circleResolventDenominator hR.continuousAt h, hK, hS, hn]
    with s hs hKs hSs hns
  let _ : FiniteDimensional ℂ (F s).range :=
    finiteDimensional_rieszCircleIntegral_range hr hs hKs hSs hzero
  have hs' : IsIdempotentElem (F s) := rieszCircleIntegral_mul_self hr hs hKs hSs
  exact finrank_range_eq_of_norm_sub_lt_one hs' ht hns

end FlatBands
