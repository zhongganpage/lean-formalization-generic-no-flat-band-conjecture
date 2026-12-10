import PeriodicAcoustic.HolomorphicCurveClosure
import PeriodicAcoustic.PhysicalAffineResolventCompactness
import PeriodicAcoustic.FibreResolventSymmetry

/-! Compact families of symmetric physical resolvents retain the
holomorphic and real spectral properties of their members upon closure. -/

noncomputable section

open Set Filter Module
open scoped Topology BoundedContinuousFunction InnerProductSpace

namespace PeriodicAcoustic

/-- With fixed increment and ellipticity floor on the real parts,
collect the resolvent curves of all symmetric base tensors. -/
def symmetricAffineResolventCurves (B : Field) (hB : BoundedField B) (k : Phase)
    (K : Set ℂ) (a : ℝ) : Set (K →ᵇ (CellL2 →L[ℂ] CellL2)) :=
  {f | ∃ (A : Field) (hA : BoundedField A), (∀ x i j, A x i j = A x j i) ∧
    ∀ z : K, RealElliptic (affineField A B (z : ℂ).re) a ∧
      f z = complexAffineResolvent A B hA hB k (z : ℂ)}

/-- A real-part ellipticity floor gives a holomorphic resolvent germ
at any complex point of the parameter set. -/
theorem analyticAt_complexAffineResolvent_of_realPart_elliptic
    (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (hBs : ∀ x i j, B x i j = B x j i) (k : Phase) (z : ℂ)
    {a : ℝ} (ha : 0 < a) (hell : RealElliptic (affineField A B z.re) a) :
    AnalyticAt ℂ (complexAffineResolvent A B hA hB k) z := by
  let P := complexAffineGraphPencil A B hA hB (-1) k
  have hu : IsUnit (P z) := (complexAffineGraphPencil_inverse_norm_bound A B hA hB hBs k z ha hell).1
  have hInv : AnalyticAt ℂ (fun w => Ring.inverse (P w)) z :=
    ((analyticOnNhd_inverse (𝕜 := ℂ) (A := formGraph 0 →L[ℂ] formGraph 0)) _ hu).comp
      (f := P) (analyticAt_complexAffineGraphPencil A B hA hB (-1) k z)
  exact Schur.analyticAt_comp_complex analyticAt_const
    (Schur.analyticAt_comp_complex hInv analyticAt_const)

/-- On a compact parameter set every admissible physical resolvent is
represented by a member of the symmetric family. -/
theorem exists_mem_symmetricAffineResolventCurves
    (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (hAs : ∀ x i j, A x i j = A x j i) (hBs : ∀ x i j, B x i j = B x j i) (k : Phase)
    {K : Set ℂ} (hK : IsCompact K) {a : ℝ} (ha : 0 < a)
    (hell : ∀ z ∈ K, RealElliptic (affineField A B z.re) a) :
    ∃ f ∈ symmetricAffineResolventCurves B hB k K a,
      ∀ z : K, f z = complexAffineResolvent A B hA hB k (z : ℂ) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hc : ContinuousOn (complexAffineResolvent A B hA hB k) K :=
    fun z hz => (analyticAt_complexAffineResolvent_of_realPart_elliptic A B hA hB hBs
      k z ha (hell z hz)).continuousAt.continuousWithinAt
  let f := BoundedContinuousFunction.mkOfCompact
    ⟨_, continuousOn_iff_continuous_domRestrict.mp hc⟩
  exact ⟨f, ⟨A,hA,hAs,fun z => ⟨hell z z.property,rfl⟩⟩, fun _ => rfl⟩

/-- The symmetric family has compact closure in uniform operator norm. -/
theorem isCompact_closure_symmetricAffineResolventCurves
    (B : Field) (hB : BoundedField B) (hBs : ∀ x i j, B x i j = B x j i)
    (k : Phase) {K : Set ℂ} (hK : IsCompact K) {a : ℝ} (ha : 0 < a) :
    IsCompact (closure (symmetricAffineResolventCurves B hB k K a)) := by
  apply (isCompact_closure_physical_affine_resolvent_curves B hB hBs k hK ha).of_isClosed_subset
    isClosed_closure
  apply closure_mono
  rintro f ⟨A,hA,_,hf⟩
  exact ⟨A,hA,hf⟩

/-- Every limit of the symmetric physical family is holomorphic on the
interior of the parameter set. -/
theorem differentiableOn_symmetricAffineResolventCurves_closure
    (B : Field) (hB : BoundedField B) (hBs : ∀ x i j, B x i j = B x j i) (k : Phase)
    {K : Set ℂ} {a : ℝ} (ha : 0 < a) {f : K →ᵇ (CellL2 →L[ℂ] CellL2)}
    (hf : f ∈ closure (symmetricAffineResolventCurves B hB k K a)) :
    DifferentiableOn ℂ (extendBoundedCurve f) (interior K) := by
  apply differentiableOn_extendBoundedCurve_of_mem_closure hf
  rintro g ⟨A,hA,_,hg⟩ z hz
  have hd := (analyticAt_complexAffineResolvent_of_realPart_elliptic A B hA hB hBs k z ha
    (hg ⟨z,interior_subset hz⟩).1).differentiableAt
  have hnear : ∀ᶠ w in 𝓝 z, w ∈ interior K := isOpen_interior.mem_nhds hz
  have heq : extendBoundedCurve g =ᶠ[𝓝 z] complexAffineResolvent A B hA hB k :=
    hnear.mono fun w hw =>
      (extendBoundedCurve_apply g ⟨w,interior_subset hw⟩).trans (hg ⟨w,interior_subset hw⟩).2
  exact (hd.congr_of_eventuallyEq heq).differentiableWithinAt

/-- At real parameters, every curve in the uniform closure remains a
compact self-adjoint positive contraction. -/
theorem real_properties_extendBoundedCurve_of_symmetricAffineResolventCurves_closure
    (B : Field) (hB : BoundedField B) (hBs : ∀ x i j, B x i j = B x j i) (k : Phase)
    {K : Set ℂ} {a : ℝ} (ha : 0 < a) {f : K →ᵇ (CellL2 →L[ℂ] CellL2)}
    (hf : f ∈ closure (symmetricAffineResolventCurves B hB k K a)) {s : ℝ} (hs : (s : ℂ) ∈ K) :
    let R : CellL2 →L[ℂ] CellL2 := extendBoundedCurve f (s : ℂ)
    IsCompactOperator R ∧ IsSelfAdjoint R ∧ ‖R‖ ≤ 1 ∧
      ∀ u : CellL2, 0 ≤ (inner ℂ u (R u)).re := by
  dsimp only
  let O := CellL2 →L[ℂ] CellL2
  let z : K := ⟨(s : ℂ),hs⟩
  rw [show extendBoundedCurve f (s : ℂ) = f z from extendBoundedCurve_apply f z]
  have hsa : IsClosed {T : O | IsSelfAdjoint T} := isClosed_eq continuous_star continuous_id
  have hnorm : IsClosed {T : O | ‖T‖ ≤ 1} := isClosed_le continuous_norm continuous_const
  have hpos : IsClosed {T : O | ∀ u : CellL2, 0 ≤ (inner ℂ u (T u)).re} := by
    simp only [Set.ofPred_forall]
    apply isClosed_iInter
    intro u
    exact isClosed_le continuous_const (Complex.continuous_re.comp
      (continuous_const.inner (continuous_id.clm_apply continuous_const)))
  have hclosed := isClosed_setOfPred_isCompactOperator.inter (hsa.inter (hnorm.inter hpos))
  apply apply_mem_of_boundedCurve_mem_closure hf z hclosed
  rintro g ⟨A,hA,hAs,hg⟩
  have hell : RealElliptic (affineField A B s) a := by simpa [z] using (hg z).1
  let hF := affineField_bounded A B hA hB s
  have hsym (x : Cell) (i j : Fin 3) : affineField A B s x i j = affineField A B s x j i := by
    simp only [affineField,hAs x i j,hBs x i j]
  have heq : g z = fibreResolvent (affineField A B s) hF a ha hell k :=
    (hg z).2.trans (complexAffineResolvent_real A B hA hB k s ha hell)
  change IsCompactOperator (g z) ∧ IsSelfAdjoint (g z) ∧ ‖g z‖ ≤ 1 ∧
    ∀ u : CellL2, 0 ≤ (inner ℂ u (g z u)).re
  rw [heq]
  exact ⟨isCompactOperator_fibreResolvent _ _ _ _ _ _, fibreResolvent_isSelfAdjoint _ _ hsym _ _ _ _,
    norm_fibreResolvent_le_one _ _ _ _ _ _, fibreResolvent_re_inner_nonneg _ _ _ _ _ _⟩

/-- The reciprocal substitution for physical energies is valid for every
nonzero eigenvalue of a positive self-adjoint contraction, including a
limit that can have a kernel. -/
theorem eigenvalue_real_pos_le_one_of_positive_contraction
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hsa : IsSelfAdjoint T) (hT : ‖T‖ ≤ 1)
    (hpos : ∀ u : H, 0 ≤ (inner ℂ u (T u)).re) {ν : ℂ} (hν : ν ≠ 0)
    (he : End.HasEigenvalue T.toLinearMap ν) :
    (ν.re : ℂ) = ν ∧ 0 < ν.re ∧ ν.re ≤ 1 := by
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa
  have hre : (ν.re : ℂ) = ν := Complex.conj_eq_iff_re.mp (hsym.conj_eigenvalue_eq_self he)
  obtain ⟨u, hu, hu₀⟩ := he.exists_hasEigenvector
  have huT : T u = ν • u := End.mem_eigenspace_iff.mp hu
  have huP : 0 < ‖u‖ := norm_pos_iff.mpr hu₀
  have huNorm : (inner ℂ u u).re = ‖u‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) u).symm
  have hp := hpos u
  rw [huT, inner_smul_right, ← hre, Complex.re_ofReal_mul, huNorm] at hp
  have hp' := (mul_nonneg_iff_of_pos_right (sq_pos_of_pos huP)).mp hp
  have hrne : ν.re ≠ 0 := fun h => hν (by simpa [h] using hre.symm)
  have hb : ‖ν‖ ≤ 1 := by
    apply (mul_le_mul_iff_left₀ huP).mp
    calc
      ‖ν‖ * ‖u‖ = ‖T u‖ := by rw [huT, norm_smul]
      _ ≤ ‖T‖ * ‖u‖ := T.le_opNorm u
      _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hT huP.le
  exact ⟨hre, lt_of_le_of_ne hp' hrne.symm, (Complex.re_le_norm ν).trans hb⟩

end PeriodicAcoustic
