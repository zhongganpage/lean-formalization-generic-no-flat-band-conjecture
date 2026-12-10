import PeriodicAcoustic.LimitResolventClusterDrift
import PeriodicAcoustic.PhysicalAffineCurveClosure
import PeriodicAcoustic.UniformAxialDrift
import PeriodicAcoustic.AxialSquareGap

/-! The uniform physical axial drift descends to resolvent limits of
bounded measurable bases, at both comparison phases. -/

noncomputable section

open Set Filter Module MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- Resolvent curves of measurable symmetric bases with prescribed
ellipticity floor and a common essential bound on their entries. -/
def boundedAxialResolventCurves (j : Fin 3) (k : Phase) (K : Set ℂ) (a M : ℝ) :
    Set (K →ᵇ (CellL2 →L[ℂ] CellL2)) :=
  {f | ∃ (A : Field) (hA : BoundedField A), (∀ x i l, A x i l = A x l i) ∧
    RealElliptic A a ∧ (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) ∧
    ∀ z : K, f z = complexAffineResolvent A (axialStiffnessField j) hA
      (axialStiffnessField_bounded j) k (z : ℂ)}

theorem boundedAxialResolventCurves_subset (j : Fin 3) (k : Phase) {K : Set ℂ}
    (hK : ∀ z ∈ K, 0 ≤ Complex.re z) (a M : ℝ) :
    boundedAxialResolventCurves j k K a M ⊆ symmetricAffineResolventCurves
      (axialStiffnessField j) (axialStiffnessField_bounded j) k K a := by
  rintro f ⟨A,hA,hAs,hEll,_,hf⟩
  exact ⟨A,hA,hAs,fun z => ⟨axial_add_nonneg_elliptic A hEll j (hK z z.property),hf z⟩⟩

/-- On a physical axial path the normalized reciprocal label is the weak
energy of the reciprocal tensor, plus the positive reference shift. -/
theorem normalizedResolventPresent_axial_rescaled (A : Field) (hA : BoundedField A)
    (hAs : ∀ x i l, A x i l = A x l i) {a : ℝ} (ha : 0 < a) (hEll : RealElliptic A a)
    (j : Fin 3) (k : Phase) (t E : ℝ)
    (hE : NormalizedResolventPresent (complexAffineResolvent A (axialStiffnessField j) hA
      (axialStiffnessField_bounded j) k (Real.exp t : ℂ)) t E) :
    Real.exp (-t) ≤ E ∧
      Present (affineField (axialStiffnessField j) A (Real.exp (-t))) k (E-Real.exp (-t)) := by
  let K := axialStiffnessField j
  let hK := axialStiffnessField_bounded j
  let F := affineField A K (Real.exp t)
  let hF := affineField_bounded A K hA hK (Real.exp t)
  have hFs (x : Cell) (i l : Fin 3) : F x i l = F x l i := by
    simp only [F,affineField,hAs x i l,K,axialStiffnessField_symmetric j x i l]
  have hFell : RealElliptic F a := axial_add_nonneg_elliptic A hEll j (Real.exp_pos t).le
  obtain ⟨ν,hν,hE,eE⟩ := hE
  change End.HasEigenvalue (complexAffineResolvent A K hA hK k (Real.exp t : ℂ)).toLinearMap ν at hE
  rw [complexAffineResolvent_real A K hA hK k (Real.exp t) ha hFell] at hE
  obtain ⟨hreal,hpos,hle⟩ := eigenvalue_real_pos_le_one_of_positive_contraction
    (fibreResolvent_isSelfAdjoint F hF hFs a ha hFell k) (norm_fibreResolvent_le_one F hF a ha hFell k)
    (fibreResolvent_re_inner_nonneg F hF a ha hFell k) hν hE
  have hshift : ((ν.re⁻¹-1 : ℝ) : ℂ)+1 = ν⁻¹ := by
    push_cast
    rw [sub_add_cancel,hreal]
  have hf : Present F k (ν.re⁻¹-1) := by
    apply (present_iff_fibreResolvent_eigenvalue F hF a ha hFell k _ (hshift ▸ inv_ne_zero hν)).mpr
    rwa [hshift,inv_inv]
  have hw := (present_reciprocal_affine A K hA hK k (Real.exp_ne_zero t) _).mp hf
  have hweakE : (Real.exp t)⁻¹*(ν.re⁻¹-1) = E-Real.exp (-t) := by
    rw [← Real.exp_neg,eE,normalizedResolventEnergy,div_eq_mul_inv]
    ring
  refine ⟨?_,?_⟩
  · rw [eE, normalizedResolventEnergy, le_div_iff₀ hpos]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
  · rwa [hweakE, ← Real.exp_neg] at hw

/-- The denominator in the uniform physical rescaled drift estimate. -/
def axialUniformDriftDenominator (a M : ℝ) : ℝ := 2*max 1 ((9*M+1)/min a 1)

theorem axialUniformDriftDenominator_pos (a M : ℝ) : 0 < axialUniformDriftDenominator a M :=
  mul_pos (by norm_num) (zero_lt_one.trans_le (le_max_left _ _))

/-- Local spectral drop at one limiting physical phase. A gap at the
central normalized energy suffices. The proof uses the spectral cluster
as a whole and allows repeated real eigenvalues. -/
theorem axial_limit_resolvent_eventually_right_drop
    (j : Fin 3) (k : Phase) {K : Set ℂ} (hK : ∀ z ∈ K, 0 ≤ Complex.re z)
    {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    {f : K →ᵇ (CellL2 →L[ℂ] CellL2)} (hf : f ∈ closure (boundedAxialResolventCurves j k K a M))
    {t : ℝ} (ht : (Real.exp t : ℂ) ∈ interior K) {ν₀ : ℂ} (hν₀ : 0 < ν₀.re)
    (he : End.HasEigenvalue (extendBoundedCurve f (Real.exp t : ℂ)).toLinearMap ν₀)
    {g : ℝ} (hg : 0 < g) (hgap : ∀ n : Index, g ≤ |momentum k n j^2-normalizedResolventEnergy t ν₀|) :
    ∃ W ∈ 𝓝 ν₀, ∀ᶠ u : ℝ in 𝓝[>] t, ∀ ν ∈ W,
      End.HasEigenvalue (extendBoundedCurve f (Real.exp u : ℂ)).toLinearMap ν →
      normalizedResolventEnergy u ν ≤ normalizedResolventEnergy t ν₀ -
        ((g/2)/(axialUniformDriftDenominator a M)/2)*(u-t) := by
  let X := K →ᵇ (CellL2 →L[ℂ] CellL2)
  let A := boundedAxialResolventCurves j k K a M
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
  have hfs := closure_mono (boundedAxialResolventCurves_subset j k hK a M) hf
  have hTprop := real_properties_extendBoundedCurve_of_symmetricAffineResolventCurves_closure
    (axialStiffnessField j) (axialStiffnessField_bounded j) (axialStiffnessField_symmetric j) k ha
    hfs (interior_subset ht)
  have hc : 0 ≤ (g/2)/(axialUniformDriftDenominator a M) :=
    div_nonneg (half_pos hg).le (axialUniformDriftDenominator_pos a M).le
  apply limit_resolventCluster_eventually_right_drop hf T hV ht hT hTprop.1 hTprop.2.1 hν₀ he
    (half_pos hg) hc
  rintro y ⟨B,hB,hBs,hEll,hbound,hBf⟩ u hu E hnear hE
  have hphys (w : ℝ) (hw : w ∈ V) (e : ℝ) (he' : NormalizedResolventPresent (T y w) w e) :=
    normalizedResolventPresent_axial_rescaled B hB hBs ha hEll j k w e (by
      let z : K := ⟨(Real.exp w : ℂ),interior_subset hw⟩
      change NormalizedResolventPresent (extendBoundedCurve y (z : ℂ)) w e at he'
      rw [extendBoundedCurve_apply, hBf z] at he'
      exact he')
  have hEphys := hphys u hu E hE
  have hgap' (n : Index) : g/2 ≤ |momentum k n j^2-E| := by
    have hdiff : |E-normalizedResolventEnergy t ν₀| < g/2 := by
      simpa only [Metric.mem_ball,Real.dist_eq] using hnear
    linarith only [abs_sub_le (momentum k n j^2) E (normalizedResolventEnergy t ν₀), hgap n, hdiff]
  have hdrift := axial_rescaled_local_collision_drift_uniform B hB hBs ha hEll hM hbound k j
    (Real.exp_pos (-u)) hEphys.1 (half_pos hg) hgap'
  let L (p : ℝ × ℝ) := (Real.exp (-p.1),p.2)
  have hL : Continuous L := (Real.continuous_exp.comp (continuous_neg.comp continuous_fst)).prodMk continuous_snd
  have huV : ∀ᶠ p : ℝ × ℝ in 𝓝 (u,E), p.1 ∈ V :=
    continuousAt_fst.tendsto.eventually (hV.mem_nhds hu)
  filter_upwards [hL.continuousAt.tendsto.eventually hdrift,huV] with p hp hpV hup hpres
  exact hp (Real.exp_le_exp.mpr (neg_le_neg hup)) (hphys p.1 hpV p.2 hpres).2

/-- The guaranteed slope for a limiting two-phase collision. -/
def axialLimitCommonDriftRate (a M : ℝ) : ℝ :=
  (Real.pi^2/2/2)/(axialUniformDriftDenominator a M)/2

theorem axialLimitCommonDriftRate_pos (a M : ℝ) : 0 < axialLimitCommonDriftRate a M :=
  half_pos (div_pos (half_pos (half_pos (sq_pos_of_pos Real.pi_pos))) (axialUniformDriftDenominator_pos a M))

/-- At a common eigenvalue on the two axial comparison phases, at least
one limiting phase supplies the uniform spectral drop. -/
theorem axial_pair_limit_resolvent_eventually_right_drop
    (j : Fin 3) {K : Set ℂ} (hK : ∀ z ∈ K, 0 ≤ Complex.re z)
    {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    {f g : K →ᵇ (CellL2 →L[ℂ] CellL2)}
    (hf : f ∈ closure (boundedAxialResolventCurves j 0 K a M))
    (hg : g ∈ closure (boundedAxialResolventCurves j (axialComparisonPhase j) K a M))
    {t : ℝ} (ht : (Real.exp t : ℂ) ∈ interior K) {ν₀ : ℂ} (hν₀ : 0 < ν₀.re)
    (he₀ : End.HasEigenvalue (extendBoundedCurve f (Real.exp t : ℂ)).toLinearMap ν₀)
    (he₁ : End.HasEigenvalue (extendBoundedCurve g (Real.exp t : ℂ)).toLinearMap ν₀) :
    ∃ W ∈ 𝓝 ν₀, ∀ᶠ u : ℝ in 𝓝[>] t, ∀ ν ∈ W,
      End.HasEigenvalue (extendBoundedCurve f (Real.exp u : ℂ)).toLinearMap ν →
      End.HasEigenvalue (extendBoundedCurve g (Real.exp u : ℂ)).toLinearMap ν →
      normalizedResolventEnergy u ν ≤ normalizedResolventEnergy t ν₀ - axialLimitCommonDriftRate a M*(u-t) := by
  have hπ : 0 < Real.pi^2/2 := half_pos (sq_pos_of_pos Real.pi_pos)
  rcases one_axialSquareValues_uniform_gap (normalizedResolventEnergy t ν₀) with h | h
  · have hh (n : Index) : Real.pi^2/2 ≤ |momentum 0 n j^2-normalizedResolventEnergy t ν₀| :=
      h _ (axialSquareValues_mem (0 : Phase) j n)
    obtain ⟨W,hW,hw⟩ := axial_limit_resolvent_eventually_right_drop j 0 hK ha hM hf ht hν₀ he₀ hπ hh
    exact ⟨W,hW,hw.mono fun _ h ν hν h₀ _ => h ν hν h₀⟩
  · have hh (n : Index) : Real.pi^2/2 ≤
        |momentum (axialComparisonPhase j) n j^2-normalizedResolventEnergy t ν₀| :=
      h _ (by simpa [axialComparisonPhase] using axialSquareValues_mem (axialComparisonPhase j) j n)
    obtain ⟨W,hW,hw⟩ := axial_limit_resolvent_eventually_right_drop j (axialComparisonPhase j)
      hK ha hM hg ht hν₀ he₁ hπ hh
    exact ⟨W,hW,hw.mono fun _ h ν hν _ h₁ => h ν hν h₁⟩

end PeriodicAcoustic
