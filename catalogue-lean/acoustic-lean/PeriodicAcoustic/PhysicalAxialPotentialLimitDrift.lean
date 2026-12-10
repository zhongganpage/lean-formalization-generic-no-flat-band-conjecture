import PeriodicAcoustic.PhysicalAxialLimitDrift
import PeriodicAcoustic.UniformAxialPotentialDrift

/-! The uniform physical potential drift passes to finite clusters in
the compact closure of the resolvent curves. -/

noncomputable section

open Set Filter Module MeasureTheory
open scoped Topology InnerProductSpace BoundedContinuousFunction

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- The axial resolvent family with a common entry bound on the principal
tensor and a common norm bound and positive floor on the shifted potential. -/
def boundedAxialPotentialResolventCurves (j : Fin 3) (k : Phase) (K : Set ℂ)
    (a b M W₀ : ℝ) : Set (K →ᵇ (CellL2 →L[ℂ] CellL2)) :=
  {f | ∃ (A : Field) (hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
    (∀ x i l, A x i l = A x l i) ∧ RealElliptic A a ∧
      (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) ∧
      IsSelfAdjoint W ∧ ComplexCoercive W b ∧ ‖W‖ ≤ W₀ ∧
      ∀ z : K, f z = complexAffineResolventWithPotential A (axialStiffnessField j)
        hA (axialStiffnessField_bounded j) W k (z : ℂ)}

theorem boundedAxialPotentialResolventCurves_subset (j : Fin 3) (k : Phase) {K : Set ℂ}
    (hK : ∀ z ∈ K, 0 ≤ Complex.re z) (a b M W₀ : ℝ) :
    boundedAxialPotentialResolventCurves j k K a b M W₀ ⊆ symmetricPotentialAffineResolventCurves
      (axialStiffnessField j) (axialStiffnessField_bounded j) k K a b := by
  rintro f ⟨A,hA,W,hAs,hEll,_,hWs,hW,_,hf⟩
  exact ⟨A,hA,W,hAs,hWs,hW,fun z => ⟨axial_add_nonneg_elliptic A hEll j (hK z z.property),hf z⟩⟩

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

/-- The normalized label of a physical resolvent eigenvalue gives the
weak shifted energy at the corresponding positive reciprocal scale. -/
theorem normalizedResolventPresent_axialPotential_inverse (A : Field) (hA : BoundedField A)
    (hAs : ∀ x i l, A x i l = A x l i) (W : CellL2 →L[ℂ] CellL2) (hWs : IsSelfAdjoint W)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hEll : RealElliptic A a) (hW : ComplexCoercive W b)
    (j : Fin 3) (k : Phase) (t E : ℝ)
    (hE : NormalizedResolventPresent (complexAffineResolventWithPotential A (axialStiffnessField j)
      hA (axialStiffnessField_bounded j) W k (Real.exp t : ℂ)) t E) :
    0 < E ∧ PresentWithPotential (affineField A (axialStiffnessField j) (Real.exp (-t))⁻¹)
      W k (E/Real.exp (-t)) := by
  let Q := axialStiffnessField j
  let hQ := axialStiffnessField_bounded j
  obtain ⟨ν,hν,he,hE⟩ := hE
  have hell : RealElliptic (affineField A Q (Real.exp t)) a :=
    axial_add_nonneg_elliptic A hEll j (Real.exp_pos t).le
  obtain ⟨_,hsa,_,hpos⟩ := real_properties_complexAffineResolventWithPotential A Q hA hQ hAs
    (axialStiffnessField_symmetric j) W hWs k (Real.exp t) ha hb hell hW
  obtain ⟨hreal,hνpos⟩ := eigenvalue_real_pos_of_positive_operator hsa hpos hν he
  refine ⟨?_,?_⟩
  · rw [hE,normalizedResolventEnergy]
    exact div_pos (Real.exp_pos _) hνpos
  · have heq : E/Real.exp (-t) = ν.re⁻¹ := by
      rw [hE,normalizedResolventEnergy]
      field_simp [Real.exp_ne_zero (-t),hνpos.ne']
    rw [heq,Real.exp_neg,inv_inv]
    apply (presentWithPotential_iff_complexAffineResolvent_eigenvalue A Q hA hQ
      (axialStiffnessField_symmetric j) W k (Real.exp t) ν.re⁻¹ ha hb hell hW
        (by rw [Complex.ofReal_inv,hreal]; exact inv_ne_zero hν)).mpr
    rwa [Complex.ofReal_inv,hreal,inv_inv]

/-- Uniform rightward decay of all normalized energies in a limiting
gapped axial cluster, with a bounded shifted potential. -/
theorem axial_limit_potentialResolvent_eventually_right_drop
    (j : Fin 3) (k : Phase) {K : Set ℂ} (hK : ∀ z ∈ K, 0 ≤ Complex.re z)
    {a b M W₀ : ℝ} (ha : 0 < a) (hb : 0 < b) (hM : 0 ≤ M)
    {f : K →ᵇ (CellL2 →L[ℂ] CellL2)}
    (hf : f ∈ closure (boundedAxialPotentialResolventCurves j k K a b M W₀))
    {t : ℝ} (ht : (Real.exp t : ℂ) ∈ interior K) {ν₀ : ℂ} (hν₀ : 0 < ν₀.re)
    (he : End.HasEigenvalue (extendBoundedCurve f (Real.exp t : ℂ)).toLinearMap ν₀)
    {g : ℝ} (hg : 0 < g) (hgap : ∀ n : Index, g ≤ |momentum k n j^2-normalizedResolventEnergy t ν₀|) :
    ∃ W ∈ 𝓝 ν₀, ∀ᶠ u : ℝ in 𝓝[>] t, ∀ ν ∈ W,
      End.HasEigenvalue (extendBoundedCurve f (Real.exp u : ℂ)).toLinearMap ν →
      normalizedResolventEnergy u ν ≤ normalizedResolventEnergy t ν₀ -
        ((g/2)/(axialPotentialUniformDriftDenominator a b M W₀)/2)*(u-t) := by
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
  have hfs := closure_mono (boundedAxialPotentialResolventCurves_subset j k hK a b M W₀) hf
  have hTprop := real_properties_potentialAffineResolventCurves_closure
    (axialStiffnessField j) (axialStiffnessField_bounded j) (axialStiffnessField_symmetric j) k ha hb
    hfs (interior_subset ht)
  have hc : 0 ≤ (g/2)/(axialPotentialUniformDriftDenominator a b M W₀) :=
    div_nonneg (half_pos hg).le (axialPotentialUniformDriftDenominator_pos a b M W₀).le
  apply limit_resolventCluster_eventually_right_drop hf T hV ht hT hTprop.1 hTprop.2.1 hν₀ he
    (half_pos hg) hc
  rintro y ⟨B,hB,W,hBs,hEll,hbound,hWs,hW,hW₀,hBf⟩ u hu E hnear hE
  have hphys (w : ℝ) (hw : w ∈ V) (e : ℝ) (he' : NormalizedResolventPresent (T y w) w e) :=
    normalizedResolventPresent_axialPotential_inverse B hB hBs W hWs ha hb hEll hW j k w e (by
      let z : K := ⟨(Real.exp w : ℂ),interior_subset hw⟩
      change NormalizedResolventPresent (extendBoundedCurve y (z : ℂ)) w e at he'
      rw [extendBoundedCurve_apply,hBf z] at he'
      exact he')
  have hEphys := hphys u hu E hE
  have hgap' (n : Index) : g/2 ≤ |momentum k n j^2-E| := by
    have hdiff : |E-normalizedResolventEnergy t ν₀| < g/2 := by
      simpa only [Metric.mem_ball,Real.dist_eq] using hnear
    linarith only [abs_sub_le (momentum k n j^2) E (normalizedResolventEnergy t ν₀), hgap n, hdiff]
  have hdrift := axial_rescaled_potential_local_collision_drift_uniform B hB hBs W hWs ha hb hEll hW
    hM hW₀ hbound k j (Real.exp_pos (-u)) hEphys.1 (half_pos hg) hgap'
  let L (p : ℝ × ℝ) := (Real.exp (-p.1),p.2)
  have hL : Continuous L := (Real.continuous_exp.comp (continuous_neg.comp continuous_fst)).prodMk continuous_snd
  have huV : ∀ᶠ p : ℝ × ℝ in 𝓝 (u,E), p.1 ∈ V :=
    continuousAt_fst.tendsto.eventually (hV.mem_nhds hu)
  filter_upwards [hL.continuousAt.tendsto.eventually hdrift,huV] with p hp hpV hup hpres
  exact hp (Real.exp_le_exp.mpr (neg_le_neg hup)) (hphys p.1 hpV p.2 hpres).2

/-- The common logarithmic drift rate supplied by the periodic and
antiperiodic axial gaps for bounded shifted potential families. -/
def axialPotentialLimitCommonDriftRate (a b M W₀ : ℝ) : ℝ :=
  (Real.pi^2/2/2)/(axialPotentialUniformDriftDenominator a b M W₀)/2

theorem axialPotentialLimitCommonDriftRate_pos (a b M W₀ : ℝ) :
    0 < axialPotentialLimitCommonDriftRate a b M W₀ :=
  half_pos (div_pos (half_pos (half_pos (sq_pos_of_pos Real.pi_pos)))
    (axialPotentialUniformDriftDenominator_pos a b M W₀))

/-- At a shared eigenvalue of the two limiting potential resolvents,
one axial comparison phase forces the uniform normalized energy drop. -/
theorem axial_pair_limit_potentialResolvent_eventually_right_drop
    (j : Fin 3) {K : Set ℂ} (hK : ∀ z ∈ K, 0 ≤ Complex.re z)
    {a b M W₀ : ℝ} (ha : 0 < a) (hb : 0 < b) (hM : 0 ≤ M)
    {f g : K →ᵇ (CellL2 →L[ℂ] CellL2)}
    (hf : f ∈ closure (boundedAxialPotentialResolventCurves j 0 K a b M W₀))
    (hg : g ∈ closure (boundedAxialPotentialResolventCurves j (axialComparisonPhase j) K a b M W₀))
    {t : ℝ} (ht : (Real.exp t : ℂ) ∈ interior K) {ν₀ : ℂ} (hν₀ : 0 < ν₀.re)
    (he₀ : End.HasEigenvalue (extendBoundedCurve f (Real.exp t : ℂ)).toLinearMap ν₀)
    (he₁ : End.HasEigenvalue (extendBoundedCurve g (Real.exp t : ℂ)).toLinearMap ν₀) :
    ∃ W ∈ 𝓝 ν₀, ∀ᶠ u : ℝ in 𝓝[>] t, ∀ ν ∈ W,
      End.HasEigenvalue (extendBoundedCurve f (Real.exp u : ℂ)).toLinearMap ν →
      End.HasEigenvalue (extendBoundedCurve g (Real.exp u : ℂ)).toLinearMap ν →
      normalizedResolventEnergy u ν ≤ normalizedResolventEnergy t ν₀ -
        axialPotentialLimitCommonDriftRate a b M W₀*(u-t) := by
  have hπ : 0 < Real.pi^2/2 := half_pos (sq_pos_of_pos Real.pi_pos)
  rcases one_axialSquareValues_uniform_gap (normalizedResolventEnergy t ν₀) with h | h
  · have hh (n : Index) : Real.pi^2/2 ≤ |momentum 0 n j^2-normalizedResolventEnergy t ν₀| :=
      h _ (axialSquareValues_mem (0 : Phase) j n)
    obtain ⟨W,hW,hw⟩ :=
      axial_limit_potentialResolvent_eventually_right_drop j 0 hK ha hb hM hf ht hν₀ he₀ hπ hh
    exact ⟨W,hW,hw.mono fun _ h ν hν h₀ _ => h ν hν h₀⟩
  · have hh (n : Index) : Real.pi^2/2 ≤
        |momentum (axialComparisonPhase j) n j^2-normalizedResolventEnergy t ν₀| :=
      h _ (by simpa [axialComparisonPhase] using axialSquareValues_mem (axialComparisonPhase j) j n)
    obtain ⟨W,hW,hw⟩ := axial_limit_potentialResolvent_eventually_right_drop j (axialComparisonPhase j)
      hK ha hb hM hg ht hν₀ he₁ hπ hh
    exact ⟨W,hW,hw.mono fun _ h ν hν _ h₁ => h ν hν h₁⟩

end PeriodicAcoustic
