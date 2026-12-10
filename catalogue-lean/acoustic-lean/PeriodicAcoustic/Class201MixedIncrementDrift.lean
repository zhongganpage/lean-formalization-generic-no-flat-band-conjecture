import PeriodicAcoustic.Class201AffineScalarGraphMatching
import PeriodicAcoustic.Class201ScalarIncrementGap
import PeriodicAcoustic.PhysicalConstantPotentialLimitDrift

/-! Uniform normalized gap drift with both principal and scalar
increments varying at the same affine scale. -/

noncomputable section

open Set Filter Module MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate BoundedContinuousFunction

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

open private background_symmetric from PeriodicAcoustic.UniformConstantPotentialDrift
open private eigenvalue_real_pos_of_positive_operator from PeriodicAcoustic.PhysicalConstantPotentialLimitDrift

private theorem rescaled_mixed_equation (A P : Field) (hA : BoundedField A)
    (hP : BoundedField P) (W J : CellL2 →L[ℂ] CellL2) (k : Phase)
    {r μ : ℝ} (hr : 0 < r) (u : formGraph k)
    (he : ∀ v : FormVector k,
      weakForm (affineField A P r⁻¹) v (formGraphEquiv k u) +
        inner ℂ v.val ((W+((r⁻¹ : ℝ) : ℂ) • J) (formGraphValue k u)) =
        ((μ/r : ℝ) : ℂ) * inner ℂ v.val (formGraphValue k u)) (v : formGraph k) :
    inner ℂ v (axialBackgroundOperator P hP J k u) +
      (r : ℂ) * inner ℂ v (axialBackgroundOperator A hA W k u) =
      (μ : ℂ) * inner ℂ (formGraphValue k v) (formGraphValue k u) := by
  let V := formGraphEquiv k v
  let U := formGraphEquiv k u
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have he' := he V
  change weakForm (affineField A P r⁻¹) V U + inner ℂ V.val ((W+((r⁻¹ : ℝ) : ℂ) • J) U.val) =
    ((μ/r : ℝ) : ℂ) * inner ℂ V.val U.val at he'
  rw [inner_axialBackgroundOperator,inner_axialBackgroundOperator]
  change (weakForm P V U + inner ℂ V.val (J U.val)) + (r : ℂ) * (weakForm A V U + inner ℂ V.val (W U.val)) =
    (μ : ℂ) * inner ℂ V.val U.val
  calc
    _ = (r : ℂ) * (weakForm (affineField A P r⁻¹) V U + inner ℂ V.val ((W+((r⁻¹ : ℝ) : ℂ) • J) U.val)) := by
      rw [affineField_weakForm A P hA hP, add_apply, smul_apply, inner_add_right, inner_smul_right, Complex.ofReal_inv]
      field_simp
      ring
    _ = _ := by
      rw [he', Complex.ofReal_div]
      field_simp


/-- A bounded nonnegative scalar increment participates in the same
reciprocal drift estimate when the full increment has a graph resolvent. -/
theorem class201_mixed_rescaled_local_collision_drift_uniform
    (P : Field) (hPb : BoundedField P) (hPs : ∀ x i j, P x i j = P x j i)
    (hPSD : RealElliptic P 0)
    (A : Field) (hA : BoundedField A) (hAs : ∀ x i j, A x i j = A x j i)
    (W J : CellL2 →L[ℂ] CellL2) (hWs : IsSelfAdjoint W)
    (hJs : IsSelfAdjoint J) (hJ : ComplexCoercive J 0)
    {a b M W₀ : ℝ} (ha : 0 < a) (hb : 0 < b) (hell : RealElliptic A a)
    (hW : ComplexCoercive W b) (hM : 0 ≤ M) (hW₀ : ‖W‖ ≤ W₀)
    (hbound : ∀ i j, ∀ᵐ x : Cell ∂volume, |A x i j| ≤ M)
    (k : Phase) {r μ δ : ℝ} (hr : 0 < r) (hμ : 0 < μ) (hδ : 0 < δ)
    {b₀ ε₀ L : ℝ} (hb₀ : 0 < b₀) (R : IncrementGraphResolventWithPotential P J k b₀)
    (hε₀ : 0 < ε₀) (hL : 0 < L)
    (hgap : ∀ f : CellL2, ε₀ * ‖f‖ ≤ ‖(1 - ((μ+b₀ : ℝ) : ℂ) • R.physical) f‖)
    (hgraph : 1 + |μ+b₀| * ‖R.graph‖ ≤ L)
    (hδle : δ ≤ b₀ * ε₀^2 / L) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (r,μ), p.1 ≤ r →
      PresentWithPotential (affineField A P p.1⁻¹) (W+((p.1⁻¹ : ℝ) : ℂ) • J) k (p.2/p.1) →
      (δ / axialPotentialUniformDriftDenominator a b M W₀) / r * (r-p.1) ≤ μ-p.2 := by
  let H := axialBackgroundOperator A hA W k
  let K := axialBackgroundOperator P hPb J k
  have hKs := background_symmetric P hPb hPs J hJs k
  let c := min a b
  let ε := min (1/2) (c/(2*(‖H‖+1)))
  have hc : 0 < c := lt_min ha hb
  have hH := axialBackgroundOperator_coercive A hA W hell hW k
  have hHs := background_symmetric A hA hAs W hWs k
  have hHnorm : ‖H‖ ≤ 9*M+W₀ :=
    (axialBackgroundOperator_norm_le_of_ae_bound A hA W k hM hbound).trans
      (add_le_add (le_refl _) hW₀)
  have hC : 0 < 2*max 1 (‖H‖/c) := mul_pos (by norm_num) (zero_lt_one.trans_le (le_max_left _ _))
  have hC' : 2*max 1 (‖H‖/c) ≤ axialPotentialUniformDriftDenominator a b M W₀ :=
    mul_le_mul_of_nonneg_left (max_le_max_left _ (div_le_div_of_nonneg_right hHnorm hc.le)) (by norm_num)
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hEll (t : ℝ) (ht : 0 < t) : RealElliptic (affineField A P t⁻¹) a :=
    affineField_elliptic_of_nonneg_psd A P hell hPSD (inv_nonneg.mpr ht.le)
  have hw := affineScalar_normalized_weak_eigenvectors_graph_close A P hA hPb hPs W J hWs hJs hJ k
    r⁻¹ (μ/r) (inv_pos.mpr hr) (div_pos hμ hr) ha hb (hEll r hr) hAs hW ε hε
  let coord (p : ℝ × ℝ) := (p.1⁻¹,p.2/p.1)
  have hcCoord : ContinuousAt coord (r,μ) :=
    (continuousAt_fst.inv₀ hr.ne').prodMk (continuousAt_snd.div continuousAt_fst hr.ne')
  have hp₀ : ∀ᶠ p : ℝ × ℝ in 𝓝 (r,μ), 0 < p.1 :=
    continuousAt_fst.tendsto.eventually (lt_mem_nhds hr)
  filter_upwards [hcCoord.tendsto.eventually hw, hp₀] with p hp hp₀ hpr hpres
  obtain ⟨u,v,hu,hv,hu',hv',hclose⟩ := hp a ha (hEll p.1 hp₀) hpres
  have he := rescaled_mixed_equation A P hA hPb W J k hr v hv'
  have hf := rescaled_mixed_equation A P hA hPb W J k hp₀ u hu' v
  have hcentral := hδle.trans (incrementResolventWithPotential_gap_le_rescaled_energy P hPb hPSD J hJ k
    hb₀ R hr.le hc hε₀ hL hgap hgraph H hH v hv he)
  have hsec : (μ-p.2)*(inner ℂ (formGraphValue k v) (formGraphValue k u)).re =
      (r-p.1)*(inner ℂ v (H u)).re := by
    have hconj := congrArg (conj : ℂ → ℂ) (he u)
    simp only [map_add, map_mul, Complex.conj_ofReal, inner_conj_symm] at hconj
    rw [show inner ℂ (K v) u = inner ℂ v (K u) from hKs v u,
      show inner ℂ (H v) u = inner ℂ v (H u) from hHs v u] at hconj
    have ht := congrArg Complex.re hf
    have hr := congrArg Complex.re hconj
    simp only [Complex.add_re, Complex.re_ofReal_mul] at ht hr
    nlinarith only [ht, hr]
  have hd := drift_of_graph_secant k H hc hH hr hpr hδ hv hu hcentral hsec hclose
  have hcoef := div_le_div_of_nonneg_right (div_le_div_of_nonneg_left hδ.le hC hC') hr.le
  exact (mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr hpr)).trans hd

/-- Mixed physical curves with uniform background bounds. -/
def boundedMixedAffineResolventCurves (P : Field) (hP : BoundedField P) (J : CellL2 →L[ℂ] CellL2) (k : Phase) (K : Set ℂ)
    (a b M W₀ : ℝ) : Set (K →ᵇ (CellL2 →L[ℂ] CellL2)) :=
  {f | ∃ (A : Field) (hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
    (∀ x i l, A x i l = A x l i) ∧ RealElliptic A a ∧
      (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) ∧
      IsSelfAdjoint W ∧ ComplexCoercive W b ∧ ‖W‖ ≤ W₀ ∧
      ∀ z : K, f z = complexAffineResolventWithAffinePotential A P hA hP W J k (z : ℂ)}

theorem boundedMixedAffineResolventCurves_subset (P : Field) (hP : BoundedField P) (J : CellL2 →L[ℂ] CellL2)
    (hPSD : RealElliptic P 0) (k : Phase) {K : Set ℂ}
    (hK : ∀ z ∈ K, 0 ≤ Complex.re z) (a b M W₀ : ℝ) :
    boundedMixedAffineResolventCurves P hP J k K a b M W₀ ⊆
      symmetricAffineScalarResolventCurves P hP J k K a b := by
  rintro f ⟨A,hA,W,hAs,hEll,_,hWs,hW,_,hf⟩
  exact ⟨A,hA,W,hAs,hWs,hW,fun z =>
    ⟨affineField_elliptic_of_nonneg_psd A P hEll hPSD (hK z z.property),hf z⟩⟩

/-- Physical normalized energy for a real mixed affine adjustment. -/
theorem normalizedResolventPresent_mixedAffine_inverse (A P : Field)
    (hA : BoundedField A) (hP : BoundedField P) (hAs : ∀ x i l, A x i l = A x l i)
    (hPs : ∀ x i l, P x i l = P x l i) (hPSD : RealElliptic P 0)
    (W J : CellL2 →L[ℂ] CellL2) (hWs : IsSelfAdjoint W)
    (hJs : IsSelfAdjoint J) (hJ : ComplexCoercive J 0)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hEll : RealElliptic A a) (hW : ComplexCoercive W b)
    (k : Phase) (t E : ℝ)
    (hE : NormalizedResolventPresent (complexAffineResolventWithAffinePotential A P
      hA hP W J k (Real.exp t : ℂ)) t E) :
    0 < E ∧ PresentWithPotential (affineField A P (Real.exp (-t))⁻¹) (W+(((Real.exp (-t))⁻¹ : ℝ) : ℂ) • J)
      k (E/Real.exp (-t)) := by
  obtain ⟨ν,hν,he,hE⟩ := hE
  have hell : RealElliptic (affineField A P (Real.exp t)) a :=
    affineField_elliptic_of_nonneg_psd A P hEll hPSD (Real.exp_pos t).le
  let Wt := W + (Real.exp t : ℂ) • J
  have hW' : ComplexCoercive Wt b := affinePotential_coercive W J hJs hJ hW
    (Real.exp t : ℂ) (Real.exp_pos t).le
  have hWs' : IsSelfAdjoint Wt := by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    exact hWs.isSymmetric.add (hJs.isSymmetric.smul (Complex.conj_ofReal (Real.exp t)))
  obtain ⟨_,hsa,_,hpos⟩ := real_properties_complexAffineResolventWithPotential A P hA hP hAs
    hPs Wt hWs' k (Real.exp t) ha hb hell hW'
  obtain ⟨hreal,hνpos⟩ := eigenvalue_real_pos_of_positive_operator hsa hpos hν he
  refine ⟨?_,?_⟩
  · rw [hE,normalizedResolventEnergy]
    exact div_pos (Real.exp_pos _) hνpos
  · have heq : E/Real.exp (-t) = ν.re⁻¹ := by
      rw [hE,normalizedResolventEnergy]
      field_simp [Real.exp_ne_zero (-t),hνpos.ne']
    rw [heq,Real.exp_neg,inv_inv]
    apply (presentWithPotential_iff_complexAffineResolvent_eigenvalue A P hA hP hPs Wt k
      (Real.exp t) ν.re⁻¹ ha hb hell hW'
        (by rw [Complex.ofReal_inv,hreal]; exact inv_ne_zero hν)).mpr
    rwa [Complex.ofReal_inv,hreal,inv_inv]

/-- The uniform mixed gap estimate survives norm limits of the physical
compact resolvent family. -/
theorem class201_mixed_limit_resolvent_eventually_right_drop
    (P : Field) (hP : BoundedField P) (hPs : ∀ x i j, P x i j = P x j i)
    (hPSD : RealElliptic P 0) (J : CellL2 →L[ℂ] CellL2) (hJs : IsSelfAdjoint J)
    (hJ : ComplexCoercive J 0) (k : Phase)
    {K : Set ℂ} (hK : ∀ z ∈ K, 0 ≤ Complex.re z)
    {a b M W₀ : ℝ} (ha : 0 < a) (hb : 0 < b) (hM : 0 ≤ M)
    {f : K →ᵇ (CellL2 →L[ℂ] CellL2)}
    (hf : f ∈ closure (boundedMixedAffineResolventCurves P hP J k K a b M W₀))
    {t : ℝ} (ht : (Real.exp t : ℂ) ∈ interior K) {ν₀ : ℂ} (hν₀ : 0 < ν₀.re)
    (he : End.HasEigenvalue (extendBoundedCurve f (Real.exp t : ℂ)).toLinearMap ν₀)
    {b₀ ε L ρ : ℝ} (hb₀ : 0 < b₀) (R : IncrementGraphResolventWithPotential P J k b₀)
    (hε : 0 < ε) (hL : 0 < L) (hρ : 0 < ρ)
    (hgap : ∀ E ∈ Metric.ball (normalizedResolventEnergy t ν₀) ρ, ∀ f : CellL2,
      ε * ‖f‖ ≤ ‖(1 - ((E+b₀ : ℝ) : ℂ) • R.physical) f‖)
    (hgraph : ∀ E ∈ Metric.ball (normalizedResolventEnergy t ν₀) ρ,
      1 + |E+b₀| * ‖R.graph‖ ≤ L) :
    ∃ W ∈ 𝓝 ν₀, ∀ᶠ u : ℝ in 𝓝[>] t, ∀ ν ∈ W,
      End.HasEigenvalue (extendBoundedCurve f (Real.exp u : ℂ)).toLinearMap ν →
      normalizedResolventEnergy u ν ≤ normalizedResolventEnergy t ν₀ -
        ((b₀ * ε^2 / L) / axialPotentialUniformDriftDenominator a b M W₀ / 2) * (u-t) := by
  let X := K →ᵇ (CellL2 →L[ℂ] CellL2)
  let T (y : X) (u : ℝ) := extendBoundedCurve y (Real.exp u : ℂ)
  let V := (fun u : ℝ => (Real.exp u : ℂ)) ⁻¹' interior K
  have hcon : Continuous (fun u : ℝ => (Real.exp u : ℂ)) := Complex.continuous_ofReal.comp Real.continuous_exp
  have hV : IsOpen V := isOpen_interior.preimage hcon
  have hT (y : X) (u : ℝ) (hu : u ∈ V) : ContinuousAt (Function.uncurry T) (y,u) := by
    let J (p : X × ℝ) := (p.1,(Real.exp p.2 : ℂ))
    have hJ : Continuous J := continuous_fst.prodMk (hcon.comp continuous_snd)
    change ContinuousAt (Function.uncurry (extendBoundedCurve (K := K) (E := CellL2 →L[ℂ] CellL2)) ∘ J) (y,u)
    have hc : ContinuousAt (Function.uncurry (extendBoundedCurve (K := K) (E := CellL2 →L[ℂ] CellL2)))
        (J (y,u)) := continuousAt_uncurry_extendBoundedCurve y hu
    exact hc.comp hJ.continuousAt
  have hfs := closure_mono (boundedMixedAffineResolventCurves_subset P hP J hPSD k hK a b M W₀) hf
  have hTprop := real_properties_affineScalarResolventCurves_closure P hP hPs J hJs hJ k hK ha hb hfs (interior_subset ht)
  have hδ : 0 < b₀ * ε^2 / L := by positivity
  have hc : 0 ≤ (b₀ * ε^2 / L) / axialPotentialUniformDriftDenominator a b M W₀ :=
    div_nonneg hδ.le (axialPotentialUniformDriftDenominator_pos a b M W₀).le
  apply limit_resolventCluster_eventually_right_drop hf T hV ht hT hTprop.1 hTprop.2.1 hν₀ he hρ hc
  rintro y ⟨A,hA,W,hAs,hEll,hbound,hWs,hW,hW₀,hAf⟩ u hu E hnear hE
  have hphys (w : ℝ) (hw : w ∈ V) (e : ℝ) (he' : NormalizedResolventPresent (T y w) w e) :=
    normalizedResolventPresent_mixedAffine_inverse A P hA hP hAs hPs hPSD W J hWs hJs hJ ha hb hEll hW
      k w e (by
        let z : K := ⟨(Real.exp w : ℂ),interior_subset hw⟩
        change NormalizedResolventPresent (extendBoundedCurve y (z : ℂ)) w e at he'
        rw [extendBoundedCurve_apply,hAf z] at he'
        exact he')
  have hEphys := hphys u hu E hE
  have hdrift := class201_mixed_rescaled_local_collision_drift_uniform P hP hPs hPSD A hA hAs
    W J hWs hJs hJ ha hb hEll hW hM hW₀ hbound k (Real.exp_pos (-u)) hEphys.1 hδ
    hb₀ R hε hL (hgap E hnear) (hgraph E hnear) le_rfl
  let coord (p : ℝ × ℝ) := (Real.exp (-p.1),p.2)
  have hcoord : Continuous coord := (Real.continuous_exp.comp (continuous_neg.comp continuous_fst)).prodMk continuous_snd
  have huV : ∀ᶠ p : ℝ × ℝ in 𝓝 (u,E), p.1 ∈ V :=
    continuousAt_fst.tendsto.eventually (hV.mem_nhds hu)
  filter_upwards [hcoord.continuousAt.tendsto.eventually hdrift,huV] with p hp hpV hup hpres
  exact hp (Real.exp_le_exp.mpr (neg_le_neg hup)) (hphys p.1 hpV p.2 hpres).2

end PeriodicAcoustic
