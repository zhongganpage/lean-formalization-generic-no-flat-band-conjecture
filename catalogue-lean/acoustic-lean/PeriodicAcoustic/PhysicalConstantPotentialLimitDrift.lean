import PeriodicAcoustic.PhysicalAxialPotentialNonpersistence
import PeriodicAcoustic.UniformConstantPotentialDrift

/-! Uniform drift of a compact family of physical constant-increment fibres
persists in its resolvent limits. -/

noncomputable section

open Set Filter Module MeasureTheory Matrix
open scoped Topology InnerProductSpace BoundedContinuousFunction
namespace PeriodicAcoustic
attribute [local instance] circleHaarMeasureSpace

/-- The constant coefficient field of a real positive semidefinite increment. -/
abbrev constantIncrementField (B : Matrix (Fin 3) (Fin 3) ℝ) (hB : B.PosSemidef) : Field :=
  (constantTensor (fun i j => B i j) (real_psd_symmetric hB)).field

theorem constantIncrementField_bounded (B : Matrix (Fin 3) (Fin 3) ℝ) (hB : B.PosSemidef) :
    BoundedField (constantIncrementField B hB) :=
  (constantTensor (fun i j => B i j) (real_psd_symmetric hB)).boundedField

theorem constantIncrementField_symmetric (B : Matrix (Fin 3) (Fin 3) ℝ) (hB : B.PosSemidef) :
    ∀ x i j, constantIncrementField B hB x i j = constantIncrementField B hB x j i := by
  intro x i j
  simpa only [constantIncrementField, constantTensor_field] using real_psd_symmetric hB i j

/-- Physical resolvent curves with a fixed direction and common bounds on the
principal tensor and positive shifted potential. -/
def boundedPotentialAffineResolventCurves (P : Field) (hP : BoundedField P) (k : Phase) (K : Set ℂ)
    (a b M W₀ : ℝ) : Set (K →ᵇ (CellL2 →L[ℂ] CellL2)) :=
  {f | ∃ (A : Field) (hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
    (∀ x i l, A x i l = A x l i) ∧ RealElliptic A a ∧
      (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) ∧
      IsSelfAdjoint W ∧ ComplexCoercive W b ∧ ‖W‖ ≤ W₀ ∧
      ∀ z : K, f z = complexAffineResolventWithPotential A P hA hP W k (z : ℂ)}

theorem boundedPotentialAffineResolventCurves_subset (P : Field) (hP : BoundedField P)
    (hPSD : RealElliptic P 0) (k : Phase) {K : Set ℂ}
    (hK : ∀ z ∈ K, 0 ≤ Complex.re z) (a b M W₀ : ℝ) :
    boundedPotentialAffineResolventCurves P hP k K a b M W₀ ⊆
      symmetricPotentialAffineResolventCurves P hP k K a b := by
  rintro f ⟨A,hA,W,hAs,hEll,_,hWs,hW,_,hf⟩
  exact ⟨A,hA,W,hAs,hWs,hW,fun z =>
    ⟨affineField_elliptic_of_nonneg_psd A P hEll hPSD (hK z z.property),hf z⟩⟩

private theorem eigenvalue_real_pos_of_positive_operator
    {T : CellL2 →L[ℂ] CellL2} (hTs : IsSelfAdjoint T)
    (hpos : ∀ u : CellL2, 0 ≤ (inner ℂ u (T u)).re) {ν : ℂ} (hν : ν ≠ 0)
    (he : End.HasEigenvalue T.toLinearMap ν) : (ν.re : ℂ) = ν ∧ 0 < ν.re := by
  have hre : (ν.re : ℂ) = ν :=
    Complex.conj_eq_iff_re.mp (hTs.isSymmetric.conj_eigenvalue_eq_self he)
  obtain ⟨u,hu,hu₀⟩ := he.exists_hasEigenvector
  have he' : T u = ν • u := End.mem_eigenspace_iff.mp hu
  have huNorm : (inner ℂ u u).re = ‖u‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) u).symm
  have h := hpos u
  rw [he',inner_smul_right,← hre,Complex.re_ofReal_mul,huNorm] at h
  have hre₀ := (mul_nonneg_iff_of_pos_right (sq_pos_of_pos (norm_pos_iff.mpr hu₀))).mp h
  have hne : ν.re ≠ 0 := fun h => hν (by simpa [h] using hre.symm)
  exact ⟨hre,lt_of_le_of_ne hre₀ hne.symm⟩

/-- At a positive physical adjustment the normalized resolvent eigenvalue
recovers the weak shifted energy divided by the adjustment. -/
theorem normalizedResolventPresent_potentialAffine_inverse (A P : Field)
    (hA : BoundedField A) (hP : BoundedField P) (hAs : ∀ x i l, A x i l = A x l i)
    (hPs : ∀ x i l, P x i l = P x l i) (hPSD : RealElliptic P 0)
    (W : CellL2 →L[ℂ] CellL2) (hWs : IsSelfAdjoint W)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hEll : RealElliptic A a) (hW : ComplexCoercive W b)
    (k : Phase) (t E : ℝ)
    (hE : NormalizedResolventPresent (complexAffineResolventWithPotential A P
      hA hP W k (Real.exp t : ℂ)) t E) :
    0 < E ∧ PresentWithPotential (affineField A P (Real.exp (-t))⁻¹) W k (E/Real.exp (-t)) := by
  obtain ⟨ν,hν,he,hE⟩ := hE
  have hell : RealElliptic (affineField A P (Real.exp t)) a :=
    affineField_elliptic_of_nonneg_psd A P hEll hPSD (Real.exp_pos t).le
  obtain ⟨_,hsa,_,hpos⟩ := real_properties_complexAffineResolventWithPotential A P hA hP hAs
    hPs W hWs k (Real.exp t) ha hb hell hW
  obtain ⟨hreal,hνpos⟩ := eigenvalue_real_pos_of_positive_operator hsa hpos hν he
  refine ⟨?_,?_⟩
  · rw [hE,normalizedResolventEnergy]
    exact div_pos (Real.exp_pos _) hνpos
  · have heq : E/Real.exp (-t) = ν.re⁻¹ := by
      rw [hE,normalizedResolventEnergy]
      field_simp [Real.exp_ne_zero (-t),hνpos.ne']
    rw [heq,Real.exp_neg,inv_inv]
    apply (presentWithPotential_iff_complexAffineResolvent_eigenvalue A P hA hP hPs W k
      (Real.exp t) ν.re⁻¹ ha hb hell hW
        (by rw [Complex.ofReal_inv,hreal]; exact inv_ne_zero hν)).mpr
    rwa [Complex.ofReal_inv,hreal,inv_inv]

/-- A limit of physical resolvent curves retains rightward normalized energy
drop at every Fourier-separated positive cluster. -/
theorem constant_limit_potentialResolvent_eventually_right_drop
    (B : Matrix (Fin 3) (Fin 3) ℝ) (hB : B.PosSemidef) (k : Phase)
    {K : Set ℂ} (hK : ∀ z ∈ K, 0 ≤ Complex.re z)
    {a b M W₀ : ℝ} (ha : 0 < a) (hb : 0 < b) (hM : 0 ≤ M)
    {f : K →ᵇ (CellL2 →L[ℂ] CellL2)}
    (hf : f ∈ closure (boundedPotentialAffineResolventCurves (constantIncrementField B hB)
      (constantIncrementField_bounded B hB) k K a b M W₀))
    {t : ℝ} (ht : (Real.exp t : ℂ) ∈ interior K) {ν₀ : ℂ} (hν₀ : 0 < ν₀.re)
    (he : End.HasEigenvalue (extendBoundedCurve f (Real.exp t : ℂ)).toLinearMap ν₀)
    {g : ℝ} (hg : 0 < g) (hgap : ∀ n : Index, g ≤ |constantModeEnergy B k n-normalizedResolventEnergy t ν₀|) :
    ∃ W ∈ 𝓝 ν₀, ∀ᶠ u : ℝ in 𝓝[>] t, ∀ ν ∈ W,
      End.HasEigenvalue (extendBoundedCurve f (Real.exp u : ℂ)).toLinearMap ν →
      normalizedResolventEnergy u ν ≤ normalizedResolventEnergy t ν₀ -
        ((g/2)/(axialPotentialUniformDriftDenominator a b M W₀)/2)*(u-t) := by
  let P := constantIncrementField B hB
  let hP := constantIncrementField_bounded B hB
  have hPs := constantIncrementField_symmetric B hB
  have hPSD := constantTensor_realElliptic_zero B hB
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
  have hfs := closure_mono (boundedPotentialAffineResolventCurves_subset P hP hPSD k hK a b M W₀) hf
  have hTprop := real_properties_potentialAffineResolventCurves_closure P hP hPs k ha hb hfs (interior_subset ht)
  have hc : 0 ≤ (g/2)/(axialPotentialUniformDriftDenominator a b M W₀) :=
    div_nonneg (half_pos hg).le (axialPotentialUniformDriftDenominator_pos a b M W₀).le
  apply limit_resolventCluster_eventually_right_drop hf T hV ht hT hTprop.1 hTprop.2.1 hν₀ he
    (half_pos hg) hc
  rintro y ⟨A,hA,W,hAs,hEll,hbound,hWs,hW,hW₀,hAf⟩ u hu E hnear hE
  have hphys (w : ℝ) (hw : w ∈ V) (e : ℝ) (he' : NormalizedResolventPresent (T y w) w e) :=
    normalizedResolventPresent_potentialAffine_inverse A P hA hP hAs hPs hPSD W hWs ha hb hEll hW
      k w e (by
        let z : K := ⟨(Real.exp w : ℂ),interior_subset hw⟩
        change NormalizedResolventPresent (extendBoundedCurve y (z : ℂ)) w e at he'
        rw [extendBoundedCurve_apply,hAf z] at he'
        exact he')
  have hEphys := hphys u hu E hE
  have hgap' (n : Index) : g/2 ≤ |constantModeEnergy B k n-E| := by
    have hdiff : |E-normalizedResolventEnergy t ν₀| < g/2 := by
      simpa only [Metric.mem_ball,Real.dist_eq] using hnear
    linarith only [abs_sub_le (constantModeEnergy B k n) E (normalizedResolventEnergy t ν₀), hgap n, hdiff]
  have hdrift := constantIncrement_rescaled_potential_local_collision_drift_uniform B hB A hA hAs
    W hWs ha hb hEll hW hM hW₀ hbound k (Real.exp_pos (-u)) hEphys.1 (half_pos hg) hgap'
  let L (p : ℝ × ℝ) := (Real.exp (-p.1),p.2)
  have hL : Continuous L := (Real.continuous_exp.comp (continuous_neg.comp continuous_fst)).prodMk continuous_snd
  have huV : ∀ᶠ p : ℝ × ℝ in 𝓝 (u,E), p.1 ∈ V :=
    continuousAt_fst.tendsto.eventually (hV.mem_nhds hu)
  filter_upwards [hL.continuousAt.tendsto.eventually hdrift,huV] with p hp hpV hup hpres
  exact hp (Real.exp_le_exp.mpr (neg_le_neg hup)) (hphys p.1 hpV p.2 hpres).2

/-- The drop rate after transporting the Fourier gap to a limit cluster. -/
def constantPotentialLimitDriftRate (g a b M W₀ : ℝ) : ℝ :=
  (g/2)/(axialPotentialUniformDriftDenominator a b M W₀)/2

theorem constantPotentialLimitDriftRate_pos {g a b M W₀ : ℝ} (hg : 0 < g) :
    0 < constantPotentialLimitDriftRate g a b M W₀ :=
  half_pos (div_pos (half_pos hg) (axialPotentialUniformDriftDenominator_pos a b M W₀))

private theorem log_potentialResolvent_properties
    (P : Field) (hP : BoundedField P) (hPs : ∀ x i j, P x i j = P x j i)
    (hPSD : RealElliptic P 0) (k : Phase) {K : Set ℂ} (hK : ∀ z ∈ K, 0 ≤ z.re)
    {a b M W₀ : ℝ} (ha : 0 < a) (hb : 0 < b)
    {f : K →ᵇ (CellL2 →L[ℂ] CellL2)}
    (hf : f ∈ closure (boundedPotentialAffineResolventCurves P hP k K a b M W₀))
    {t : ℝ} (ht : (Real.exp t : ℂ) ∈ interior K) :
    AnalyticAt ℝ (axialLogResolvent f) t ∧ IsCompactOperator (axialLogResolvent f t) ∧
      IsSelfAdjoint (axialLogResolvent f t) ∧ ‖axialLogResolvent f t‖ ≤ b⁻¹ ∧
      ∀ u : CellL2, 0 ≤ (inner ℂ u (axialLogResolvent f t u)).re := by
  have hfs := closure_mono (boundedPotentialAffineResolventCurves_subset P hP hPSD k hK a b M W₀) hf
  have hA := (differentiableOn_potentialAffineResolventCurves_closure P hP hPs
    k ha hb hfs).analyticOnNhd isOpen_interior _ ht
  have hE : AnalyticAt ℝ (fun u : ℝ => (Real.exp u : ℂ)) t :=
    (Complex.ofRealCLM.analyticAt _).comp (f := Real.exp) analyticAt_rexp
  exact ⟨(hA.restrictScalars (𝕜 := ℝ)).comp (f := fun u : ℝ => (Real.exp u : ℂ)) hE,
    real_properties_potentialAffineResolventCurves_closure P hP hPs k ha hb hfs (interior_subset ht)⟩

/-- A pair of constant-increment limit curves cannot persist at a common
shifted energy when the two Fourier dispersions separate on the prescribed
finite normalized energy corridor. -/
theorem constant_limit_potential_nonpersistence_of_finite_corridor
    (B : Matrix (Fin 3) (Fin 3) ℝ) (hB : B.PosSemidef) (k₀ k₁ : Phase)
    {K : Set ℂ} (hK : ∀ z ∈ K, 0 ≤ z.re) {a b M W₀ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hM : 0 ≤ M) {f g : K →ᵇ (CellL2 →L[ℂ] CellL2)}
    (hf : f ∈ closure (boundedPotentialAffineResolventCurves (constantIncrementField B hB)
      (constantIncrementField_bounded B hB) k₀ K a b M W₀))
    (hg : g ∈ closure (boundedPotentialAffineResolventCurves (constantIncrementField B hB)
      (constantIncrementField_bounded B hB) k₁ K a b M W₀))
    {L R C s E δ : ℝ} (hbox : ∀ u ∈ Icc L R, (Real.exp u : ℂ) ∈ interior K)
    (hδ : 0 < δ) (hgap : ∀ e ∈ Icc 0 C,
      eitherSpectralGap (range (constantModeEnergy B k₀)) (range (constantModeEnergy B k₁)) e δ)
    (hs : 0 < s) (ht : Real.log s ∈ Ioo L R) (hE : b ≤ E) (hEC : E/s < C)
    (hLength : E/s < constantPotentialLimitDriftRate δ a b M W₀*(R-Real.log s)) :
    ¬ (∀ W ∈ 𝓝 ((E : ℂ)⁻¹), ∀ᶠ u : ℝ in 𝓝 s, ∃ ν ∈ W, ν ≠ 0 ∧
      End.HasEigenvalue (extendBoundedCurve f (u : ℂ)).toLinearMap ν ∧
      End.HasEigenvalue (extendBoundedCurve g (u : ℂ)).toLinearMap ν) := by
  let P := constantIncrementField B hB
  let hP := constantIncrementField_bounded B hB
  have hPs := constantIncrementField_symmetric B hB
  have hPSD := constantTensor_realElliptic_zero B hB
  have hlabel : axialLogSpectralLabel (Real.log s,E/s) = (E : ℂ)⁻¹ := by
    simp only [axialLogSpectralLabel, Real.exp_neg, Real.exp_log hs]
    push_cast
    have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have hEC' : (E : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hb.trans_le hE).ne'
    field_simp
  have hlogE : b*Real.exp (-Real.log s) ≤ E/s := by
    rw [Real.exp_neg,Real.exp_log hs,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hE hs.le
  intro hp
  refine log_resolvent_nonpersistence_of_bounded_finite_drift (axialLogResolvent f) (axialLogResolvent g)
    hb (constantPotentialLimitDriftRate_pos (a := a) (b := b) (M := M) (W₀ := W₀) hδ)
    (fun u hu => log_potentialResolvent_properties P hP hPs hPSD k₀ hK ha hb hf (hbox u hu))
    (fun u hu => log_potentialResolvent_properties P hP hPs hPSD k₁ hK ha hb hg (hbox u hu))
    ?_ ht hlogE hEC hLength ?_
  · intro u hu ν₀ hν₀ hcap he₀ he₁
    have hpos : 0 < normalizedResolventEnergy u ν₀ := div_pos (Real.exp_pos _) hν₀
    rcases hgap _ ⟨hpos.le,hcap⟩ with hh | hh
    · obtain ⟨W,hW,hw⟩ := constant_limit_potentialResolvent_eventually_right_drop B hB k₀ hK ha hb hM
        hf (hbox u hu) hν₀ he₀ hδ (fun n => hh _ (mem_range_self n))
      exact ⟨W,hW,hw.mono fun _ h ν hν h₀ _ => h ν hν h₀⟩
    · obtain ⟨W,hW,hw⟩ := constant_limit_potentialResolvent_eventually_right_drop B hB k₁ hK ha hb hM
        hg (hbox u hu) hν₀ he₁ hδ (fun n => hh _ (mem_range_self n))
      exact ⟨W,hW,hw.mono fun _ h ν hν _ h₁ => h ν hν h₁⟩
  · intro W hW
    have hexp : Tendsto Real.exp (𝓝 (Real.log s)) (𝓝 s) := by
      simpa only [Real.exp_log hs] using (Real.continuous_exp.continuousAt (x := Real.log s)).tendsto
    exact hexp.eventually (hp W (hlabel ▸ hW))

end PeriodicAcoustic
