import PeriodicAcoustic.PhysicalAffineCurveClosure
import PeriodicAcoustic.AxialSlopeSign

/-! Uniform resolvent compactness with a bounded positive zero-order term
on the ordinary mass space. -/

noncomputable section

open Set Filter UnitAddTorus
open scoped Topology InnerProductSpace ComplexConjugate BoundedContinuousFunction

namespace PeriodicAcoustic

/-- The fixed-graph representation of a bounded zero-order term. -/
def fixedGraphPotential (W : CellL2 →L[ℂ] CellL2) : formGraph 0 →L[ℂ] formGraph 0 :=
  (formGraphValue 0).adjoint.comp (W.comp (formGraphValue 0))

theorem inner_fixedGraphPotential (W : CellL2 →L[ℂ] CellL2) (v u : formGraph 0) :
    inner ℂ v (fixedGraphPotential W u) =
      inner ℂ (formGraphValue 0 v) (W (formGraphValue 0 u)) := by
  simp only [fixedGraphPotential,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]

/-- The reference pencil varies the conductivity through the material
parameter and includes the fixed positive term W on the value space. -/
def complexAffineGraphPencilWithPotential (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (W : CellL2 →L[ℂ] CellL2) (k : Phase) (z : ℂ) : formGraph 0 →L[ℂ] formGraph 0 :=
  complexAffineGraphPencil A B hA hB 0 k z + fixedGraphPotential W

theorem complexAffineGraphPencilWithPotential_eq_affine (A B : Field)
    (hA : BoundedField A) (hB : BoundedField B) (W : CellL2 →L[ℂ] CellL2) (k : Phase) (z : ℂ) :
    complexAffineGraphPencilWithPotential A B hA hB W k z =
      (formPencil A hA 0 k + fixedGraphPotential W) + z • formPencil B hB 0 k := by
  rw [complexAffineGraphPencilWithPotential, complexAffineGraphPencil_eq_affine, add_right_comm]

/-- The graph coercivity constant depends only on the principal
ellipticity, the positive zero-order floor, and the fixed Bloch phase. -/
theorem complexAffineGraphPencilWithPotential_coercive (A B : Field)
    (hA : BoundedField A) (hB : BoundedField B) (hBs : ∀ x i j, B x i j = B x j i)
    (W : CellL2 →L[ℂ] CellL2) (k : Phase) (z : ℂ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hell : RealElliptic (affineField A B z.re) a)
    (hW : ComplexCoercive W b) :
    ComplexCoercive (complexAffineGraphPencilWithPotential A B hA hB W k z)
      (min a b / (‖(formGraphShift k 0).toContinuousLinearMap‖+1)^2) := by
  let F := affineField A B z.re
  let hF := affineField_bounded A B hA hB z.re
  let S := formGraphShift 0 k
  let C := ‖(formGraphShift k 0).toContinuousLinearMap‖+1
  intro x
  let u := formGraphEquiv k (S x)
  have hBu : (inner ℂ x (formPencil B hB 0 k x)).im = 0 := by
    rw [inner_formPencil_physical,Complex.ofReal_zero,zero_mul,sub_zero]
    have hIm := congrArg Complex.im (Inertia.weakForm_conjugate hBs u u)
    simp only [Complex.conj_im] at hIm
    linarith only [hIm]
  have hRe :
      (inner ℂ x (complexAffineGraphPencilWithPotential A B hA hB W k z x)).re =
        (inner ℂ x ((formPencil F hF 0 k + fixedGraphPotential W) x)).re := by
    have hFreal : formPencil F hF 0 k = complexAffineGraphPencil A B hA hB 0 k (z.re : ℂ) :=
      (complexAffineGraphPencil_real A B hA hB 0 k z.re).symm
    rw [hFreal,complexAffineGraphPencilWithPotential,complexAffineGraphPencil_eq_affine,
      complexAffineGraphPencil_eq_affine]
    simp only [add_apply,smul_apply,inner_add_right,Complex.add_re]
    rw [inner_smul_right x _ z,inner_smul_right x _ (z.re : ℂ)]
    simp only [Complex.mul_re,hBu,mul_zero,sub_zero,Complex.ofReal_re]
  have hbackground : inner ℂ x ((formPencil F hF 0 k + fixedGraphPotential W) x) =
      inner ℂ (S x) (axialBackgroundOperator F hF W k (S x)) := by
    rw [add_apply,inner_add_right,inner_fixedGraphPotential,inner_formPencil_physical,
      inner_axialBackgroundOperator]
    simp only [Complex.ofReal_zero,zero_mul,sub_zero,S,formGraphValue_shift]
  have hC : 0 < C := by dsimp [C]; positivity
  have hnorm : ‖x‖ ≤ C*‖S x‖ := by
    have h := (formGraphShift k 0).toContinuousLinearMap.le_opNorm (S x)
    change ‖(formGraphShift k 0) (S x)‖ ≤ ‖(formGraphShift k 0).toContinuousLinearMap‖ * ‖S x‖ at h
    rw [show (formGraphShift k 0) (S x) = x from (formGraphShift 0 k).symm_apply_apply x] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  have hsq : ‖x‖^2 / C^2 ≤ ‖S x‖^2 := (div_le_iff₀ (sq_pos_of_pos hC)).mpr (by
    have h := pow_le_pow_left₀ (norm_nonneg x) hnorm 2
    rwa [mul_pow,mul_comm (C^2)] at h)
  rw [hRe,hbackground]
  change min a b / C^2 * ‖x‖^2 ≤ (inner ℂ (S x) (axialBackgroundOperator F hF W k (S x))).re
  calc
    _ = min a b * (‖x‖^2/C^2) := by ring
    _ ≤ min a b * ‖S x‖^2 := mul_le_mul_of_nonneg_left hsq (le_min ha.le hb.le)
    _ ≤ _ := axialBackgroundOperator_coercive F hF W hell hW k (S x)

/-- The graph inverse exists and has a common bound on the complex
parameter set controlled by real-part ellipticity. -/
theorem complexAffineGraphPencilWithPotential_inverse_bound (A B : Field)
    (hA : BoundedField A) (hB : BoundedField B) (hBs : ∀ x i j, B x i j = B x j i)
    (W : CellL2 →L[ℂ] CellL2) (k : Phase) (z : ℂ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hell : RealElliptic (affineField A B z.re) a)
    (hW : ComplexCoercive W b) :
    IsUnit (complexAffineGraphPencilWithPotential A B hA hB W k z) ∧
      ‖Ring.inverse (complexAffineGraphPencilWithPotential A B hA hB W k z)‖ ≤
        (min a b / (‖(formGraphShift k 0).toContinuousLinearMap‖+1)^2)⁻¹ := by
  have hcoer := complexAffineGraphPencilWithPotential_coercive A B hA hB hBs W k z ha hb hell hW
  have hc : 0 < min a b / (‖(formGraphShift k 0).toContinuousLinearMap‖+1)^2 :=
    div_pos (lt_min ha hb) (by positivity)
  let T := hcoer.equiv hc
  have hT : (T : formGraph 0 →L[ℂ] formGraph 0) = complexAffineGraphPencilWithPotential A B hA hB W k z := rfl
  refine ⟨⟨T.toUnit,hT⟩,?_⟩
  rw [← hT,ContinuousLinearMap.ringInverse_equiv,ContinuousLinearMap.inverse_equiv]
  exact hcoer.norm_inverse_le hc

/-- The physical value-space resolvent is the compressed graph inverse. -/
def complexAffineResolventWithPotential (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (W : CellL2 →L[ℂ] CellL2) (k : Phase) (z : ℂ) : CellL2 →L[ℂ] CellL2 :=
  (formGraphValue 0).comp ((Ring.inverse (complexAffineGraphPencilWithPotential A B hA hB W k z)).comp
    (formGraphValue 0).adjoint)

theorem analyticAt_complexAffineResolventWithPotential (A B : Field)
    (hA : BoundedField A) (hB : BoundedField B) (hBs : ∀ x i j, B x i j = B x j i)
    (W : CellL2 →L[ℂ] CellL2) (k : Phase) (z : ℂ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hell : RealElliptic (affineField A B z.re) a)
    (hW : ComplexCoercive W b) :
    AnalyticAt ℂ (complexAffineResolventWithPotential A B hA hB W k) z := by
  let P := complexAffineGraphPencilWithPotential A B hA hB W k
  have hPa : AnalyticAt ℂ P z :=
    (analyticAt_complexAffineGraphPencil A B hA hB 0 k z).add analyticAt_const
  have hU : IsUnit (P z) :=
    (complexAffineGraphPencilWithPotential_inverse_bound A B hA hB hBs W k z ha hb hell hW).1
  have hInv : AnalyticAt ℂ (fun w => Ring.inverse (P w)) z :=
    ((analyticOnNhd_inverse (𝕜 := ℂ) (A := formGraph 0 →L[ℂ] formGraph 0)) _ hU).comp (f := P) hPa
  exact Schur.analyticAt_comp_complex analyticAt_const
    (Schur.analyticAt_comp_complex hInv analyticAt_const)

/-- Physical curves with symmetric data and a prescribed positive
zero-order floor. Additional uniform upper bounds can be imposed by
passing to a subfamily. -/
def symmetricPotentialAffineResolventCurves (B : Field) (hB : BoundedField B) (k : Phase)
    (K : Set ℂ) (a b : ℝ) : Set (K →ᵇ (CellL2 →L[ℂ] CellL2)) :=
  {f | ∃ (A : Field) (hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
    (∀ x i j, A x i j = A x j i) ∧ IsSelfAdjoint W ∧ ComplexCoercive W b ∧
    ∀ z : K, RealElliptic (affineField A B (z : ℂ).re) a ∧
      f z = complexAffineResolventWithPotential A B hA hB W k (z : ℂ)}

/-- Each admissible shifted potential resolvent defines a bounded
continuous curve on a compact parameter set. -/
theorem exists_mem_symmetricPotentialAffineResolventCurves
    (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (hAs : ∀ x i j, A x i j = A x j i) (hBs : ∀ x i j, B x i j = B x j i)
    (W : CellL2 →L[ℂ] CellL2) (hWs : IsSelfAdjoint W) (k : Phase)
    {K : Set ℂ} (hK : IsCompact K) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hW : ComplexCoercive W b) (hell : ∀ z ∈ K, RealElliptic (affineField A B z.re) a) :
    ∃ f ∈ symmetricPotentialAffineResolventCurves B hB k K a b,
      ∀ z : K, f z = complexAffineResolventWithPotential A B hA hB W k (z : ℂ) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hc : ContinuousOn (complexAffineResolventWithPotential A B hA hB W k) K :=
    fun z hz => (analyticAt_complexAffineResolventWithPotential A B hA hB hBs W k z ha hb
      (hell z hz) hW).continuousAt.continuousWithinAt
  let f := BoundedContinuousFunction.mkOfCompact
    ⟨_, continuousOn_iff_continuous_domRestrict.mp hc⟩
  exact ⟨f,⟨A,hA,W,hAs,hWs,hW,fun z => ⟨hell z z.property,rfl⟩⟩,fun _ => rfl⟩

set_option maxHeartbeats 900000 in
/-- The value-space family has compact closure in uniform operator norm.
The upper norm bound on W is unnecessary for this compactness step. -/
theorem isCompact_closure_symmetricPotentialAffineResolventCurves
    (B : Field) (hB : BoundedField B) (hBs : ∀ x i j, B x i j = B x j i)
    (k : Phase) {K : Set ℂ} (hK : IsCompact K) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsCompact (closure (symmetricPotentialAffineResolventCurves B hB k K a b)) := by
  let M := (min a b / (‖(formGraphShift k 0).toContinuousLinearMap‖+1)^2)⁻¹
  have hM : 0 ≤ M := by dsimp [M]; positivity
  apply (isCompact_closure_affine_sandwich_curves (formGraphValue 0) isCompactOperator_formGraphValue hK M
    ‖formPencil B hB 0 k‖ hM (norm_nonneg (formPencil B hB 0 k))).of_isClosed_subset isClosed_closure
  apply closure_mono
  rintro f ⟨A,hA,W,_,_,hW,hf⟩
  refine ⟨formPencil A hA 0 k + fixedGraphPotential W,formPencil B hB 0 k,le_rfl,fun z => ?_⟩
  obtain ⟨hz,hNz⟩ := complexAffineGraphPencilWithPotential_inverse_bound A B hA hB hBs W k z
    ha hb (hf z).1 hW
  rw [← complexAffineGraphPencilWithPotential_eq_affine]
  exact ⟨hz,hNz,(hf z).2⟩

/-- The full compact closure is holomorphic on the parameter interior. -/
theorem differentiableOn_potentialAffineResolventCurves_closure
    (B : Field) (hB : BoundedField B) (hBs : ∀ x i j, B x i j = B x j i)
    (k : Phase) {K : Set ℂ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {f : K →ᵇ (CellL2 →L[ℂ] CellL2)}
    (hf : f ∈ closure (symmetricPotentialAffineResolventCurves B hB k K a b)) :
    DifferentiableOn ℂ (extendBoundedCurve f) (interior K) := by
  apply differentiableOn_extendBoundedCurve_of_mem_closure hf
  rintro g ⟨A,hA,W,_,_,hW,hg⟩ z hz
  have hd := (analyticAt_complexAffineResolventWithPotential A B hA hB hBs W k z ha hb
    (hg ⟨z,interior_subset hz⟩).1 hW).differentiableAt
  have hnear : ∀ᶠ w in 𝓝 z, w ∈ interior K := isOpen_interior.mem_nhds hz
  have heq : extendBoundedCurve g =ᶠ[𝓝 z] complexAffineResolventWithPotential A B hA hB W k :=
    hnear.mono fun w hw =>
      (extendBoundedCurve_apply g ⟨w,interior_subset hw⟩).trans (hg ⟨w,interior_subset hw⟩).2
  exact (hd.congr_of_eventuallyEq heq).differentiableWithinAt

/-- Real values of the shifted potential resolvent are compact,
self-adjoint and positive. Their norm is bounded by the reciprocal
of the zero-order floor, independently of the principal tensor. -/
theorem real_properties_complexAffineResolventWithPotential
    (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (hAs : ∀ x i j, A x i j = A x j i) (hBs : ∀ x i j, B x i j = B x j i)
    (W : CellL2 →L[ℂ] CellL2) (hWs : IsSelfAdjoint W) (k : Phase) (s : ℝ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hell : RealElliptic (affineField A B s) a)
    (hW : ComplexCoercive W b) :
    let R := complexAffineResolventWithPotential A B hA hB W k (s : ℂ)
    IsCompactOperator R ∧ IsSelfAdjoint R ∧ ‖R‖ ≤ b⁻¹ ∧
      ∀ f : CellL2, 0 ≤ (inner ℂ f (R f)).re := by
  let F := affineField A B s
  let hF := affineField_bounded A B hA hB s
  let P := complexAffineGraphPencilWithPotential A B hA hB W k (s : ℂ)
  let V := formGraphValue 0
  let R := complexAffineResolventWithPotential A B hA hB W k (s : ℂ)
  change IsCompactOperator R ∧ IsSelfAdjoint R ∧ ‖R‖ ≤ b⁻¹ ∧
    ∀ f : CellL2, 0 ≤ (inner ℂ f (R f)).re
  have hPreal : P = formPencil F hF 0 k + fixedGraphPotential W := by
    change complexAffineGraphPencilWithPotential A B hA hB W k (s : ℂ) =
      formPencil F hF 0 k + fixedGraphPotential W
    rw [complexAffineGraphPencilWithPotential,complexAffineGraphPencil_real]
  have hFsym (x : Cell) (i j : Fin 3) : F x i j = F x j i := by
    simp only [F, affineField, hAs x i j, hBs x i j]
  have hPs : IsSelfAdjoint P := by
    rw [hPreal]
    have hFsa : IsSelfAdjoint (formPencil F hF 0 k) :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (Inertia.formPencil_symmetric F hF hFsym 0 k)
    have hWsa : IsSelfAdjoint (fixedGraphPotential W) := hWs.adjoint_conj V
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro u v
    change inner ℂ ((formPencil F hF 0 k + fixedGraphPotential W) u) v =
      inner ℂ u ((formPencil F hF 0 k + fixedGraphPotential W) v)
    have hFsym' : inner ℂ (formPencil F hF 0 k u) v = inner ℂ u (formPencil F hF 0 k v) :=
      hFsa.isSymmetric u v
    have hWsym : inner ℂ (fixedGraphPotential W u) v = inner ℂ u (fixedGraphPotential W v) :=
      hWsa.isSymmetric u v
    simp only [add_apply,inner_add_left,inner_add_right]
    rw [hFsym',hWsym]
  have hPu : IsUnit P :=
    (complexAffineGraphPencilWithPotential_inverse_bound A B hA hB hBs W k (s : ℂ) ha hb hell hW).1
  have hRs : IsSelfAdjoint R := by
    let Q := Ring.inverse P
    have he (u : formGraph 0) : P (Q u) = u :=
      congrArg (fun T : formGraph 0 →L[ℂ] formGraph 0 => T u) (Ring.mul_inverse_cancel P hPu)
    have hPi : IsSelfAdjoint Q := by
      apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      intro u v
      have h := hPs.isSymmetric (Q u) (Q v)
      change inner ℂ (P (Q u)) (Q v) = inner ℂ (Q u) (P (Q v)) at h
      change inner ℂ (Q u) v = inner ℂ u (Q v)
      simpa only [he] using h.symm
    change IsSelfAdjoint (V.comp (Q.comp V.adjoint))
    simpa only [ContinuousLinearMap.comp_assoc] using hPi.conj_adjoint V
  have hlow (f : CellL2) : b * ‖R f‖^2 ≤ (inner ℂ (R f) f).re := by
    let y := Ring.inverse P (V.adjoint f)
    let u := formGraphEquiv k (formGraphShift 0 k y)
    have he : P y = V.adjoint f := by
      exact congrArg (fun Q : formGraph 0 →L[ℂ] formGraph 0 => Q (V.adjoint f))
        (Ring.mul_inverse_cancel P hPu)
    change b * ‖V y‖^2 ≤ (inner ℂ (V y) f).re
    rw [← ContinuousLinearMap.adjoint_inner_right, ← he,hPreal,add_apply,inner_add_right,
      Complex.add_re,inner_fixedGraphPotential,inner_formPencil_physical]
    simp only [Complex.ofReal_zero,zero_mul,sub_zero]
    have hK : 0 ≤ kinetic k (mFourierCoeff u.val) :=
      tsum_nonneg fun i => mul_nonneg (modeWeight_nonneg k i) (sq_nonneg _)
    have ha' := (mul_nonneg ha.le hK).trans (weakForm_floor hF hell u)
    exact (hW (V y)).trans (le_add_of_nonneg_left ha')
  refine ⟨isCompactOperator_formGraphValue.comp_clm _,hRs,?_,?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hb.le)
    intro f
    by_cases hRf : R f = 0
    · rw [hRf,norm_zero]
      exact mul_nonneg (inv_nonneg.mpr hb.le) (norm_nonneg _)
    have hRp := norm_pos_iff.mpr hRf
    have hmul : ‖R f‖ * (b * ‖R f‖) ≤ ‖R f‖ * ‖f‖ := by
      calc
        _ = b * ‖R f‖^2 := by ring
        _ ≤ _ := (hlow f).trans (re_inner_le_norm (𝕜 := ℂ) (R f) f)
    calc
      ‖R f‖ ≤ ‖f‖ / b := (le_div_iff₀ hb).mpr (by
        rw [mul_comm]
        exact le_of_mul_le_mul_left hmul hRp)
      _ = b⁻¹ * ‖f‖ := by ring
  · intro f
    rw [← inner_conj_symm f (R f),Complex.conj_re]
    exact (mul_nonneg hb.le (sq_nonneg _)).trans (hlow f)

/-- At every real point of the parameter set, the uniform closure
retains compactness, self-adjointness and the positive resolvent bounds. -/
theorem real_properties_potentialAffineResolventCurves_closure
    (B : Field) (hB : BoundedField B) (hBs : ∀ x i j, B x i j = B x j i)
    (k : Phase) {K : Set ℂ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {f : K →ᵇ (CellL2 →L[ℂ] CellL2)}
    (hf : f ∈ closure (symmetricPotentialAffineResolventCurves B hB k K a b))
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
  exact real_properties_complexAffineResolventWithPotential A B hA hB hAs hBs W hWs k s ha hb
    (by simpa [z] using (hg z).1) hW

end PeriodicAcoustic
