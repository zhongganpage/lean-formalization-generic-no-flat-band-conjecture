import PeriodicAcoustic.PotentialAffineFibreEigenvectors

/-! Holomorphic compact resolvent curves with simultaneous affine
conductivity and affine bounded real potential. -/

noncomputable section

open Set Filter UnitAddTorus
open scoped Topology InnerProductSpace ComplexConjugate BoundedContinuousFunction

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- At real nonnegative scale the increment is nonnegative. On the
complex half-plane the same real floor follows by self-adjointness. -/
theorem affinePotential_coercive (W J : CellL2 →L[ℂ] CellL2)
    (hJs : IsSelfAdjoint J) (hJ : ComplexCoercive J 0) {b : ℝ} (hW : ComplexCoercive W b)
    (z : ℂ) (hz : 0 ≤ z.re) : ComplexCoercive (W+z • J) b := by
  intro u
  have hsym := hJs.isSymmetric u u
  change inner ℂ (J u) u = inner ℂ u (J u) at hsym
  rw [← inner_conj_symm (𝕜 := ℂ) (J u) u] at hsym
  have him : (inner ℂ u (J u)).im = 0 := by
    have h := congrArg Complex.im hsym
    simp only [Complex.conj_im] at h
    linarith
  have hp : 0 ≤ (inner ℂ u (J u)).re := by
    simpa only [zero_mul] using hJ u
  have h := hW u
  change b*‖u‖^2 ≤ (inner ℂ u ((W+z • J) u)).re
  rw [add_apply, smul_apply, inner_add_right, inner_smul_right, Complex.add_re,
    Complex.mul_re, him, mul_zero, sub_zero]
  exact h.trans (le_add_of_nonneg_right (mul_nonneg hz hp))

/-- The fixed-graph representation respects the affine sum of potentials. -/
theorem fixedGraphPotential_affine (W J : CellL2 →L[ℂ] CellL2) (z : ℂ) :
    fixedGraphPotential (W+z • J) = fixedGraphPotential W + z • fixedGraphPotential J := by
  ext u : 1
  apply ext_inner_left ℂ
  intro v
  rw [add_apply, smul_apply, inner_add_right, inner_smul_right,
    inner_fixedGraphPotential, inner_fixedGraphPotential, inner_fixedGraphPotential,
    add_apply, smul_apply, inner_add_right, inner_smul_right]

/-- Rewrite the mixed affine graph pencil with a single coefficient of
the complex parameter. -/
theorem class201_affineScalarPencil_eq (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (W J : CellL2 →L[ℂ] CellL2) (k : Phase) (z : ℂ) :
    complexAffineGraphPencilWithPotential A B hA hB (W+z • J) k z =
      (formPencil A hA 0 k + fixedGraphPotential W) +
      z • (formPencil B hB 0 k + fixedGraphPotential J) := by
  rw [complexAffineGraphPencilWithPotential_eq_affine, fixedGraphPotential_affine, smul_add]
  abel

theorem analyticAt_class201_affineScalarPencil (A B : Field)
    (hA : BoundedField A) (hB : BoundedField B) (W J : CellL2 →L[ℂ] CellL2)
    (k : Phase) (z : ℂ) :
    AnalyticAt ℂ (fun w => complexAffineGraphPencilWithPotential A B hA hB (W+w • J) k w) z := by
  have hW : AnalyticAt ℂ (fun w : ℂ => W+w • J) z :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hJ : AnalyticAt ℂ (fun w : ℂ => fixedGraphPotential (W+w • J)) z :=
    Schur.analyticAt_comp_complex analyticAt_const
      (Schur.analyticAt_comp_complex hW analyticAt_const)
  exact (analyticAt_complexAffineGraphPencil A B hA hB 0 k z).add hJ

/-- Mixed affine physical resolvent in ordinary mass. -/
def complexAffineResolventWithAffinePotential (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (W J : CellL2 →L[ℂ] CellL2) (k : Phase) (z : ℂ) : CellL2 →L[ℂ] CellL2 :=
  complexAffineResolventWithPotential A B hA hB (W+z • J) k z

/-- The resolvent for simultaneous affine perturbations is holomorphic at
every point where the ellipticity and zero-order coercivity bounds hold. -/
theorem analyticAt_complexAffineResolventWithAffinePotential (A B : Field)
    (hA : BoundedField A) (hB : BoundedField B) (hBs : ∀ x i j, B x i j = B x j i)
    (W J : CellL2 →L[ℂ] CellL2) (k : Phase) (z : ℂ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hell : RealElliptic (affineField A B z.re) a)
    (hW : ComplexCoercive (W+z • J) b) :
    AnalyticAt ℂ (complexAffineResolventWithAffinePotential A B hA hB W J k) z := by
  let P (w : ℂ) := complexAffineGraphPencilWithPotential A B hA hB (W+w • J) k w
  have hPa : AnalyticAt ℂ P z := analyticAt_class201_affineScalarPencil A B hA hB W J k z
  have hU : IsUnit (P z) :=
    (complexAffineGraphPencilWithPotential_inverse_bound A B hA hB hBs (W+z • J) k z ha hb hell hW).1
  have hInv : AnalyticAt ℂ (fun w => Ring.inverse (P w)) z :=
    ((analyticOnNhd_inverse (𝕜 := ℂ) (A := formGraph 0 →L[ℂ] formGraph 0)) _ hU).comp (f := P) hPa
  exact Schur.analyticAt_comp_complex analyticAt_const
    (Schur.analyticAt_comp_complex hInv analyticAt_const)

/-- Physical curves with separately fixed principal and bounded zero-order
increments. The background potential is allowed to vary in the family. -/
def symmetricAffineScalarResolventCurves (B : Field) (hB : BoundedField B) (J : CellL2 →L[ℂ] CellL2)
    (k : Phase) (K : Set ℂ) (a b : ℝ) : Set (K →ᵇ (CellL2 →L[ℂ] CellL2)) :=
  {f | ∃ (A : Field) (hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
    (∀ x i j, A x i j = A x j i) ∧ IsSelfAdjoint W ∧ ComplexCoercive W b ∧
    ∀ z : K, RealElliptic (affineField A B (z : ℂ).re) a ∧
      f z = complexAffineResolventWithAffinePotential A B hA hB W J k (z : ℂ)}

/-- Real nonnegative parameter sets retain ellipticity after passing to
the complex rectangle and the entire fixed mixed increment remains affine. -/
theorem exists_mem_symmetricAffineScalarResolventCurves
    (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (hAs : ∀ x i j, A x i j = A x j i) (hBs : ∀ x i j, B x i j = B x j i)
    (W J : CellL2 →L[ℂ] CellL2) (hWs : IsSelfAdjoint W) (hJs : IsSelfAdjoint J)
    (hJ : ComplexCoercive J 0) (k : Phase)
    {K : Set ℂ} (hK : IsCompact K) (hK₀ : ∀ z ∈ K, 0 ≤ z.re)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hW : ComplexCoercive W b) (hell : ∀ z ∈ K, RealElliptic (affineField A B z.re) a) :
    ∃ f ∈ symmetricAffineScalarResolventCurves B hB J k K a b,
      ∀ z : K, f z = complexAffineResolventWithAffinePotential A B hA hB W J k (z : ℂ) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hc : ContinuousOn (complexAffineResolventWithAffinePotential A B hA hB W J k) K :=
    fun z hz => (analyticAt_complexAffineResolventWithAffinePotential A B hA hB hBs W J k z ha hb
      (hell z hz) (affinePotential_coercive W J hJs hJ hW z (hK₀ z hz))).continuousAt.continuousWithinAt
  let f := BoundedContinuousFunction.mkOfCompact
    ⟨_, continuousOn_iff_continuous_domRestrict.mp hc⟩
  exact ⟨f,⟨A,hA,W,hAs,hWs,hW,fun z => ⟨hell z z.property,rfl⟩⟩,fun _ => rfl⟩

set_option maxHeartbeats 1200000 in
/-- The same compactness mechanism applies to the actual affine scalar
increment. Only the single fixed incremental graph operator enters the slope bound. -/
theorem isCompact_closure_symmetricAffineScalarResolventCurves
    (B : Field) (hB : BoundedField B) (hBs : ∀ x i j, B x i j = B x j i)
    (J : CellL2 →L[ℂ] CellL2) (hJs : IsSelfAdjoint J) (hJ : ComplexCoercive J 0)
    (k : Phase) {K : Set ℂ} (hK : IsCompact K) (hK₀ : ∀ z ∈ K, 0 ≤ z.re)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsCompact (closure (symmetricAffineScalarResolventCurves B hB J k K a b)) := by
  let M := (min a b / (‖(formGraphShift k 0).toContinuousLinearMap‖+1)^2)⁻¹
  let L := formPencil B hB 0 k + fixedGraphPotential J
  have hM : 0 ≤ M := by dsimp [M]; positivity
  apply (isCompact_closure_affine_sandwich_curves (formGraphValue 0) isCompactOperator_formGraphValue hK M
    ‖L‖ hM (norm_nonneg L)).of_isClosed_subset isClosed_closure
  apply closure_mono
  rintro f ⟨A,hA,W,_,_,hW,hf⟩
  refine ⟨formPencil A hA 0 k + fixedGraphPotential W,L,le_rfl,fun z => ?_⟩
  obtain ⟨hz,hNz⟩ := complexAffineGraphPencilWithPotential_inverse_bound A B hA hB hBs
    (W+(z : ℂ) • J) k z ha hb (hf z).1 (affinePotential_coercive W J hJs hJ hW z (hK₀ z z.property))
  rw [show L = formPencil B hB 0 k + fixedGraphPotential J from rfl, ← class201_affineScalarPencil_eq]
  exact ⟨hz,hNz,(hf z).2⟩

/-- Compact limits of the physical mixed curves retain holomorphy. -/
theorem differentiableOn_affineScalarResolventCurves_closure
    (B : Field) (hB : BoundedField B) (hBs : ∀ x i j, B x i j = B x j i)
    (J : CellL2 →L[ℂ] CellL2) (hJs : IsSelfAdjoint J) (hJ : ComplexCoercive J 0)
    (k : Phase) {K : Set ℂ} (hK₀ : ∀ z ∈ K, 0 ≤ z.re)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {f : K →ᵇ (CellL2 →L[ℂ] CellL2)}
    (hf : f ∈ closure (symmetricAffineScalarResolventCurves B hB J k K a b)) :
    DifferentiableOn ℂ (extendBoundedCurve f) (interior K) := by
  apply differentiableOn_extendBoundedCurve_of_mem_closure hf
  rintro g ⟨A,hA,W,_,_,hW,hg⟩ z hz
  have hd := (analyticAt_complexAffineResolventWithAffinePotential A B hA hB hBs W J k z ha hb
    (hg ⟨z,interior_subset hz⟩).1 (affinePotential_coercive W J hJs hJ hW z (hK₀ z (interior_subset hz)))).differentiableAt
  have hnear : ∀ᶠ w in 𝓝 z, w ∈ interior K := isOpen_interior.mem_nhds hz
  have heq : extendBoundedCurve g =ᶠ[𝓝 z] complexAffineResolventWithAffinePotential A B hA hB W J k :=
    hnear.mono fun w hw =>
      (extendBoundedCurve_apply g ⟨w,interior_subset hw⟩).trans (hg ⟨w,interior_subset hw⟩).2
  exact (hd.congr_of_eventuallyEq heq).differentiableWithinAt

/-- The mixed physical resolvent limits are compact, positive and
self-adjoint at every real parameter in the underlying rectangle. -/
theorem real_properties_affineScalarResolventCurves_closure
    (B : Field) (hB : BoundedField B) (hBs : ∀ x i j, B x i j = B x j i)
    (J : CellL2 →L[ℂ] CellL2) (hJs : IsSelfAdjoint J) (hJ : ComplexCoercive J 0)
    (k : Phase) {K : Set ℂ} (hK₀ : ∀ z ∈ K, 0 ≤ z.re)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {f : K →ᵇ (CellL2 →L[ℂ] CellL2)}
    (hf : f ∈ closure (symmetricAffineScalarResolventCurves B hB J k K a b))
    {s : ℝ} (hs : (s : ℂ) ∈ K) :
    let R : CellL2 →L[ℂ] CellL2 := extendBoundedCurve f (s : ℂ)
    IsCompactOperator R ∧ IsSelfAdjoint R ∧ ‖R‖ ≤ b⁻¹ ∧
      ∀ u : CellL2, 0 ≤ (inner ℂ u (R u)).re := by
  dsimp only
  let O := CellL2 →L[ℂ] CellL2
  let z : K := ⟨(s : ℂ),hs⟩
  rw [show extendBoundedCurve f (s : ℂ) = f z from extendBoundedCurve_apply f z]
  have hsa : IsClosed {T : O | IsSelfAdjoint T} := isClosed_eq continuous_star continuous_id
  have hnorm : IsClosed {T : O | ‖T‖ ≤ b⁻¹} := isClosed_le continuous_norm continuous_const
  have hpos : IsClosed {T : O | ∀ u : CellL2, 0 ≤ (inner ℂ u (T u)).re} := by
    simp only [Set.ofPred_forall]
    apply isClosed_iInter
    intro u
    exact isClosed_le continuous_const (Complex.continuous_re.comp
      (continuous_const.inner (continuous_id.clm_apply continuous_const)))
  have hclosed := isClosed_setOfPred_isCompactOperator.inter (hsa.inter (hnorm.inter hpos))
  apply apply_mem_of_boundedCurve_mem_closure hf z hclosed
  rintro g ⟨A,hA,W,hAs,hWs,hW,hg⟩
  change IsCompactOperator (g z) ∧ IsSelfAdjoint (g z) ∧ ‖g z‖ ≤ b⁻¹ ∧
    ∀ u : CellL2, 0 ≤ (inner ℂ u (g z u)).re
  rw [(hg z).2]
  have hWs' : IsSelfAdjoint (W+(s : ℂ) • J) := by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    exact hWs.isSymmetric.add (hJs.isSymmetric.smul (Complex.conj_ofReal s))
  exact real_properties_complexAffineResolventWithPotential A B hA hB hAs hBs
    (W+(s : ℂ) • J) hWs' k s ha hb
    (by simpa [z] using (hg z).1) (affinePotential_coercive W J hJs hJ hW s (hK₀ s hs))

end PeriodicAcoustic
