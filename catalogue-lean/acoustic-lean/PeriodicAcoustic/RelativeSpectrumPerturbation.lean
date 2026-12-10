import PeriodicAcoustic.PhysicalCompactGapPanel
import PeriodicAcoustic.InertiaRelative
import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-! Relative perturbation of a form pencil inside a real spectral gap. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

private theorem exists_normalize_positive_unit {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (Q : H →L[ℂ] H) (hQ : 0 ≤ Q) (hQu : IsUnit Q) :
    ∃ W : H →L[ℂ] H, IsSelfAdjoint W ∧ IsUnit W ∧ W * Q * W = 1 := by
  have hQs : IsSelfAdjoint Q := IsSelfAdjoint.of_nonneg hQ
  have hpos r (hr : r ∈ spectrum ℝ Q) : 0 < r :=
    lt_of_le_of_ne (spectrum_nonneg_of_nonneg hQ hr)
      (fun hz => spectrum.zero_notMem ℝ hQu (hz ▸ hr))
  let f : ℝ → ℝ := fun r => (Real.sqrt r)⁻¹
  have hf : ContinuousOn f (spectrum ℝ Q) :=
    Real.continuous_sqrt.continuousOn.inv₀ (fun r hr => (Real.sqrt_pos.2 (hpos r hr)).ne')
  let W := cfc f Q
  have hW : IsSelfAdjoint W := cfc_predicate f Q
  refine ⟨W,hW,(isUnit_cfc_iff f Q hf hQs).mpr (fun _ hr =>
    inv_ne_zero (Real.sqrt_pos.2 (hpos _ hr)).ne'),?_⟩
  change cfc f Q * Q * cfc f Q = 1
  conv_lhs => enter [1,2]; rw [← cfc_id ℝ Q hQs]
  rw [← cfc_mul f id Q hf continuousOn_id,
      ← cfc_mul (fun r => f r * id r) f Q (hf.mul continuousOn_id) hf,
      ← map_one (algebraMap ℝ (H →L[ℂ] H)), ← cfc_const (1 : ℝ) Q hQs]
  apply cfc_congr
  intro r hr
  dsimp [f]
  have hroot := Real.sqrt_pos.2 (hpos r hr)
  change (Real.sqrt r)⁻¹ * r * (Real.sqrt r)⁻¹ = 1
  field_simp
  nlinarith [Real.sq_sqrt (hpos r hr).le]

private theorem norm_le_of_abs_quadratic {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T : H →L[ℂ] H) (hT : T.IsSymmetric)
    {η : ℝ} (hη : 0 ≤ η) (h : ∀ x, |(inner ℂ x (T x)).re| ≤ η * ‖x‖^2) :
    ‖T‖ ≤ η := by
  rw [T.norm_eq_iSup_rayleighQuotient hT]
  apply ciSup_le
  intro x
  by_cases hx : x = 0
  · simpa [hx,ContinuousLinearMap.rayleighQuotient] using hη
  have hp : 0 < ‖x‖^2 := pow_pos (norm_pos_iff.mpr hx) _
  rw [ContinuousLinearMap.rayleighQuotient,ContinuousLinearMap.reApplyInnerSelf_apply,
    inner_re_symm (𝕜 := ℂ) (T x) x,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact h x

private theorem inverse_bound_of_spectrum_ratio {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : H →L[ℂ] H)
    (hK : IsSelfAdjoint K) {m b : ℝ} (hb : 0 < b)
    (hden : ∀ r ∈ spectrum ℝ K, b ≤ |1-m*r|) :
    ∃ U : H →L[ℂ] H, U * (1-m • K) = 1 ∧ ‖U‖ ≤ b⁻¹ := by
  let d : ℝ → ℝ := fun r => 1-m*r
  let f : ℝ → ℝ := fun r => (d r)⁻¹
  have hd : ContinuousOn d (spectrum ℝ K) := by dsimp [d]; fun_prop
  have hn r (hr : r ∈ spectrum ℝ K) : d r ≠ 0 :=
    abs_pos.mp (hb.trans_le (hden r hr))
  have hf : ContinuousOn f (spectrum ℝ K) := hd.inv₀ hn
  have hcalc : cfc d K = 1-m • K := by
    dsimp [d]
    rw [cfc_sub (fun _ : ℝ => 1) (fun r : ℝ => m*r) K continuousOn_const (by fun_prop),
      cfc_const (1 : ℝ) K hK, map_one, cfc_const_mul_id m K hK]
  refine ⟨cfc f K,?_,?_⟩
  · rw [← hcalc, ← cfc_mul f d K hf hd, ← map_one (algebraMap ℝ (H →L[ℂ] H)),
      ← cfc_const (1 : ℝ) K hK]
    exact cfc_congr fun r hr => inv_mul_cancel₀ (hn r hr)
  · let _ : IsometricContinuousFunctionalCalculus ℝ (H →L[ℂ] H) IsSelfAdjoint :=
      IsSelfAdjoint.instIsometricContinuousFunctionalCalculus
    apply norm_cfc_le (inv_nonneg.mpr hb.le)
    intro r hr
    change ‖(d r)⁻¹‖ ≤ b⁻¹
    rw [norm_inv,Real.norm_eq_abs]
    exact (inv_le_inv₀ (hb.trans_le (hden r hr)) hb).mpr (hden r hr)

private theorem ratio_lower_bound {E δ g e : ℝ}
    (hE : 0 ≤ E) (hδ : 0 < δ) (hg : 0 < g) (he : 0 ≤ e)
    (hgap : g ≤ |e-E|) :
    g / (E + δ + g) ≤ |1 - (E + δ) * (e + δ)⁻¹| := by
  have hp : 0 < e+δ := add_pos_of_nonneg_of_pos he hδ
  have hq : 0 < E+δ+g := by positivity
  have hf : 1 - (E+δ)*(e+δ)⁻¹ = (e-E)/(e+δ) := by
    field_simp
    ring
  rw [hf,abs_div,abs_of_pos hp,div_le_div_iff₀ hq hp]
  nlinarith only [mul_le_mul_of_nonneg_left
    (le_abs_self (e-E)) hg.le, mul_le_mul_of_nonneg_right hgap
    (show 0 ≤ E+δ by positivity)]

/-- A relative perturbation below the spectral-gap ratio leaves a real
form-pencil kernel trivial. The proof uses a small positive reference shift
and does not require ordered eigenvalues. -/
theorem relative_pencil_kernel_trivial {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M Q P : H →L[ℂ] H)
    (hMc : IsCompactOperator M) (hM : IsSelfAdjoint M)
    (hQ : 0 ≤ Q) (hQu : IsUnit Q) (hP : IsSelfAdjoint P)
    {E δ g η : ℝ} (hE : 0 ≤ E) (hδ : 0 < δ) (hg : 0 < g) (hη : 0 ≤ η)
    (hηg : η < g / (E+δ+g))
    (hrel : ∀ x, |(inner ℂ x ((P - (Q - (E+δ) • M)) x)).re| ≤
      η * (inner ℂ x (Q x)).re)
    (hgap : ∀ e x, x ≠ 0 → (Q - (e+δ) • M) x = 0 → 0 ≤ e ∧ g ≤ |e-E|) :
    ∀ u, P u = 0 → u = 0 := by
  obtain ⟨W,hW,hWu,hWQ⟩ := exists_normalize_positive_unit Q hQ hQu
  have hWbij := ContinuousLinearMap.isUnit_iff_bijective.mp hWu
  let K := W * M * W
  have hKc : IsCompactOperator K := (hMc.clm_comp W).comp_clm W
  have hK : IsSelfAdjoint K := by
    change star (W*M*W) = W*M*W
    simp only [star_mul,hW.star_eq,hM.star_eq,mul_assoc]
  have hnorm e : W * (Q - (e+δ) • M) * W = 1 - (e+δ) • K := by
    rw [mul_sub,sub_mul,hWQ,mul_smul_comm,smul_mul_assoc]
  let b := g/(E+δ+g)
  have hb : 0 < b := by dsimp [b]; positivity
  have hden t (ht : t ∈ spectrum ℝ K) : b ≤ |1-(E+δ)*t| := by
    by_cases ht₀ : t = 0
    · simp only [ht₀,mul_zero,sub_zero,abs_one]
      exact (div_le_one (by positivity)).mpr (by linarith)
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₀
    have htsp : (t : ℂ) ∈ spectrum ℂ K := (spectrum.algebraMap_mem_iff ℂ).mpr ht
    obtain ⟨x,hx⟩ := ((hKc.hasEigenvalue_iff_mem_spectrum htC).mpr htsp).exists_hasEigenvector
    have hxe : K x = (t : ℂ) • x := Module.End.mem_eigenspace_iff.mp hx.1
    let e := t⁻¹-δ
    have hted : e+δ = t⁻¹ := by dsimp [e]; ring
    have hwxn : W x ≠ 0 := fun hz => hx.2 (hWbij.1 (hz.trans W.map_zero.symm))
    have hke : ((1 : H →L[ℂ] H) - (e+δ) • K) x = 0 := by
      rw [sub_apply,show (1 : H →L[ℂ] H) x = x from rfl,
        smul_apply,hxe,hted,← smul_assoc,Complex.real_smul,
        Complex.ofReal_inv,inv_mul_cancel₀ htC,one_smul,sub_self]
    have hxe₀ : (Q - (e+δ) • M) (W x) = 0 := by
      apply hWbij.1
      rw [W.map_zero]
      change (W * (Q - (e+δ) • M) * W) x = 0
      rwa [hnorm]
    obtain ⟨he₀,he⟩ := hgap e (W x) hwxn hxe₀
    simpa only [hted,inv_inv] using ratio_lower_bound hE hδ hg he₀ he
  obtain ⟨U,hUD,hU⟩ := inverse_bound_of_spectrum_ratio K hK hb hden
  let Δ₀ := P - (Q - (E+δ) • M)
  let Δ := W * Δ₀ * W
  have hΔ₀ : IsSelfAdjoint Δ₀ := by
    change star (P-(Q-(E+δ) • M)) = P-(Q-(E+δ) • M)
    simp only [star_sub,star_smul,star_trivial,hP.star_eq,
      (IsSelfAdjoint.of_nonneg hQ).star_eq,hM.star_eq]
  have hΔ : IsSelfAdjoint Δ := by
    change star (W*Δ₀*W) = W*Δ₀*W
    simp only [star_mul,hW.star_eq,hΔ₀.star_eq,mul_assoc]
  have hΔnorm : ‖Δ‖ ≤ η := by
    apply norm_le_of_abs_quadratic Δ
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hΔ) hη
    intro x
    have hΔx : inner ℂ x (Δ x) = inner ℂ (W x) (Δ₀ (W x)) := by
      change inner ℂ x (W (Δ₀ (W x))) = _
      simpa only [hW.adjoint_eq] using
        ContinuousLinearMap.adjoint_inner_right W x (Δ₀ (W x))
    have hQx : (inner ℂ (W x) (Q (W x))).re = ‖x‖^2 := by
      have ht := ContinuousLinearMap.adjoint_inner_right W x (Q (W x))
      rw [hW.adjoint_eq] at ht
      rw [← ht]
      change (inner ℂ x ((W*Q*W) x)).re = _
      rw [hWQ]
      change (inner ℂ x x).re = _
      simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
    simpa only [hΔx,hQx] using hrel (W x)
  intro u hu
  obtain ⟨x,rfl⟩ := hWbij.2 u
  have hxsum : ((1 : H →L[ℂ] H) - (E+δ) • K) x + Δ x = 0 := by
    have hsum : (1 : H →L[ℂ] H) - (E+δ) • K + Δ = W*P*W := by
      rw [← hnorm E]
      dsimp [Δ,Δ₀]
      noncomm_ring
    rw [← add_apply,hsum]
    change W (P (W x)) = 0
    rw [hu,map_zero]
  have hxU : x = -(U (Δ x)) := by
    have hl := congrArg (fun T : H →L[ℂ] H => T x) hUD
    change U (((1 : H →L[ℂ] H) - (E+δ) • K) x) = x at hl
    rw [eq_neg_of_add_eq_zero_left hxsum,map_neg] at hl
    exact hl.symm
  suffices hx : x = 0 by rw [hx,map_zero]
  by_contra hx
  have hxl : ‖x‖ ≤ (b⁻¹*η)*‖x‖ := calc
    _ = ‖U (Δ x)‖ := by simpa only [norm_neg] using congrArg norm hxU
    _ ≤ ‖U‖*‖Δ x‖ := U.le_opNorm _
    _ ≤ (b⁻¹*η)*‖x‖ := by
      rw [mul_assoc]
      exact mul_le_mul hU (Δ.le_of_opNorm_le hΔnorm x) (norm_nonneg _)
        (inv_nonneg.mpr hb.le)
  have hlt : b⁻¹*η < 1 := by
    rwa [inv_mul_eq_div,div_lt_one hb]
  exact (not_lt_of_ge hxl) (by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hlt (norm_pos_iff.mpr hx))


set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The explicit relative margin preserves omission at the same real phase.
The gap is the distance to the actual real spectrum of the base fibre. -/
theorem omitted_of_relative_spectral_gap (A B : Field) (hA : BoundedField A)
    (hB : BoundedField B) (hsA : ∀ x i j, A x i j = A x j i)
    (hsB : ∀ x i j, B x i j = B x j i) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) (k : Phase) {E g η : ℝ} (hE : 0 ≤ E)
    (hg : 0 < g) (hη : 0 ≤ η) (hrel : Inertia.RelativeOrder A B η)
    (hgap : g ≤ Metric.infDist E (realOperatorSpectrum (realFibreOperator A hA a ha hell k)))
    (hmargin : η < g / (E+g)) : ¬ Present B k E := by
  let δ := (g - η*(E+g))/(η+1)
  have hδden : 0 < η+1 := by linarith
  have hmargin' : η*(E+g) < g := (lt_div_iff₀ (by positivity)).mp hmargin
  have hδ : 0 < δ := div_pos (sub_pos.mpr hmargin') hδden
  have hδeq : δ*(η+1) = g-η*(E+g) := (div_mul_cancel₀ _ hδden.ne')
  have hsmall : η < g/(E+δ+g) := (lt_div_iff₀ (by positivity)).mpr (by nlinarith only [hδeq,hδ])
  let V := formGraphValue 0
  let M := V.adjoint.comp V
  let Q := formPencil A hA (-δ) k
  have hmass (e : ℝ) : Q - (e+δ) • M = formPencil A hA e k := by
    change Q - ((e+δ : ℝ) : ℂ) • M = _
    simp only [Q,M,V,formPencil,Complex.ofReal_neg,Complex.ofReal_add]
    module
  have hM : IsSelfAdjoint M := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change inner ℂ (V.adjoint (V x)) y = inner ℂ x (V.adjoint (V y))
    rw [ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_right]
  have hMc : IsCompactOperator M := isCompactOperator_formGraphValue.clm_comp V.adjoint
  have hmass_re (x : formGraph 0) :
      (inner ℂ (formGraphValue 0 x) (formGraphValue 0 x)).re = ‖V x‖^2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) (V x)).symm
  have hQpos (x : formGraph 0) : 0 ≤ (inner ℂ x (Q x)).re := by
    have hfloor := weakForm_floor hA hell (formGraphEquiv k (formGraphShift 0 k x))
    have hkin : 0 ≤ kinetic k (mFourierCoeff
        (formGraphEquiv k (formGraphShift 0 k x)).val) :=
      tsum_nonneg fun n => mul_nonneg (modeWeight_nonneg k n) (sq_nonneg _)
    dsimp only [Q]
    rw [inner_formPencil_physical]
    simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
      sub_zero,hmass_re]
    nlinarith only [((mul_nonneg ha.le hkin).trans hfloor),
      mul_nonneg hδ.le (sq_nonneg ‖V x‖)]
  have hQ : 0 ≤ Q := ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (ContinuousLinearMap.isPositive_def'.mpr ⟨
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
        (Inertia.formPencil_symmetric A hA hsA (-δ) k), fun x => by
          simpa only [ContinuousLinearMap.reApplyInnerSelf_apply,
            inner_re_symm (𝕜 := ℂ) (Q x) x,RCLike.re_eq_complex_re] using hQpos x⟩)
  have hQu : IsUnit Q := (isUnit_formPencil_iff_omitted A hA a ha hell (-δ) k).mpr
    (fun hp => (not_le_of_gt (neg_neg_of_pos hδ)) (present_nonneg ha.le hA hell hp))
  have hpB : IsSelfAdjoint (formPencil B hB E k) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      (Inertia.formPencil_symmetric B hB hsB E k)
  have hrel' (x : formGraph 0) :
      |(inner ℂ x ((formPencil B hB E k - (Q-(E+δ) • M)) x)).re| ≤
        η * (inner ℂ x (Q x)).re := by
    let u := formGraphEquiv k (formGraphShift 0 k x)
    have hu := hrel.weakForms hA hB u
    rw [hmass]
    simp only [sub_apply,inner_sub_right,inner_formPencil_physical,Q,Complex.sub_re,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,hmass_re]
    change |(weakForm B u u).re - E * ‖V x‖^2 -
      ((weakForm A u u).re - E * ‖V x‖^2)| ≤
      η * ((weakForm A u u).re - (-δ) * ‖V x‖^2)
    have hdelta : 0 ≤ η*δ*‖V x‖^2 := by positivity
    rw [abs_le]
    constructor <;> nlinarith only [hu.1,hu.2,hdelta]
  have hgap' e x (hx : x ≠ 0) (hz : (Q-(e+δ) • M) x = 0) :
      0 ≤ e ∧ g ≤ |e-E| := by
    rw [hmass] at hz
    have he := (present_iff_formPencil_kernel A hA e k).mpr ⟨x,hx,hz⟩
    have hmem : e ∈ realOperatorSpectrum (realFibreOperator A hA a ha hell k) := by
      rw [realFibreOperator_realSpectrum_eq_present A hA hsA a ha hell k]
      exact he
    have hd := Metric.infDist_le_dist_of_mem (x := E) hmem
    rw [Real.dist_eq,abs_sub_comm E e] at hd
    exact ⟨present_nonneg ha.le hA hell he,hgap.trans hd⟩
  intro hp
  obtain ⟨x,hx,hzero⟩ := (present_iff_formPencil_kernel B hB E k).mp hp
  exact hx (relative_pencil_kernel_trivial M Q _ hMc hM hQ hQu hpB
    hE hδ hg hη hsmall hrel' hgap' x hzero)

/-- Under a uniform reference gap panel on a bounded energy window, the
identical panel excludes all energies for the perturbed tensor. -/
theorem finite_panel_omission_of_relative_spectral_gap (A B : Field)
    (hA : BoundedField A) (hB : BoundedField B)
    (hsA : ∀ x i j, A x i j = A x j i) (hsB : ∀ x i j, B x i j = B x j i)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    {M g η : ℝ} (hg : 0 < g) (hη : 0 ≤ η)
    (hrel : Inertia.RelativeOrder A B η) (hmargin : η < g / (M+g))
    (P : Finset Phase) (hP : ∀ E ∈ Icc 0 M, ∃ k ∈ P,
      g ≤ Metric.infDist E (realOperatorSpectrum (realFibreOperator A hA a ha hell k))) :
    ∀ E ∈ Icc 0 M, ∃ k ∈ P, ¬ Present B k E := by
  intro E hE
  obtain ⟨k,hk,hgap⟩ := hP E hE
  refine ⟨k,hk,omitted_of_relative_spectral_gap A B hA hB hsA hsB a ha hell k
    hE.1 hg hη hrel hgap (hmargin.trans_le ?_)⟩
  exact div_le_div_of_nonneg_left hg.le (add_pos_of_nonneg_of_pos hE.1 hg)
    (add_le_add_left hE.2 g)


end PeriodicAcoustic
