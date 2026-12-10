import PeriodicAcoustic.UniformPhysicalNearCollisionCover
import PeriodicAcoustic.UniformBoundedPotentialAxialRebase

/-! Quantitative clearance for positive axial adjustments with bounded
self-adjoint zero-order terms, including real periodic multiplication. -/

noncomputable section

open Set Filter Module MeasureTheory UnitAddTorus
open scoped Topology BoundedContinuousFunction InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

private theorem shiftedPotential_energy_nonneg (A : Field) (hA : BoundedField A)
    (hell : RealElliptic A 0) (W : CellL2 →L[ℂ] CellL2) (hW : ComplexCoercive W 1)
    (k : Phase) (e : ℝ) (h : PresentWithPotential A W k (e+1)) : 0 ≤ e := by
  obtain ⟨u,hu,h⟩ := h
  have hweak : 0 ≤ (weakForm A u u).re := by simpa only [zero_mul] using weakForm_floor hA hell u
  have hw := hW u.val
  change 1 * ‖u.val‖^2 ≤ (inner ℂ u.val (W u.val)).re at hw
  have henergy := congrArg Complex.re (h u)
  have hnorm : (inner ℂ u.val u.val).re = ‖u.val‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) u.val).symm
  simp only [Complex.add_re,Complex.re_ofReal_mul,hnorm] at henergy
  have hprod : 0 ≤ e * ‖u.val‖^2 := by
    linarith only [hweak,hw,henergy,add_mul e 1 (‖u.val‖^2)]
  exact nonneg_of_mul_nonneg_left hprod (sq_pos_of_pos (norm_pos_iff.mpr hu))

set_option maxHeartbeats 1700000 in
/-- Uniform power-law measure estimate for shifted bounded potentials
with common norm cap and operator floor one. -/
theorem uniform_measurable_axial_shiftedPotential_nearCollision_volume_below
    (j : Fin 3) {a M W₀ s₀ s₁ H : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hs₀ : 0 < s₀) (hH : 0 ≤ H) :
    ∃ D γ δ : ℝ, 0 < D ∧ 0 < γ ∧ 0 < δ ∧
      ∀ (A : Field) (_hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
        (∀ x i l, A x i l = A x l i) → RealElliptic A a →
        (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) → IsSelfAdjoint W → ComplexCoercive W 1 → ‖W‖ ≤ W₀ →
        ∀ ε ∈ Ioo 0 δ,
          volume {s ∈ Icc s₀ s₁ | ¬ TwoPhaseShiftedPotentialWindowClearance
            (affineField A (axialStiffnessField j) s) W 0 (axialComparisonPhase j) (Icc 0 H) ε} ≤
            ENNReal.ofReal (D*ε^γ) := by
  let c := axialPotentialLimitCommonDriftRate a 1 M W₀
  have hc : 0 < c := axialPotentialLimitCommonDriftRate_pos a 1 M W₀
  let C := (H+1)/s₀+1
  let L := Real.log s₀-1
  let R := Real.log s₁+(C+1)/c
  have hC : 0 < C := by dsimp [C]; positivity
  have hR : Real.log s₁ < R := lt_add_of_pos_right _ (div_pos (by linarith) hc)
  let K : Set ℂ := Icc (Real.exp L/2) (Real.exp R+1) ×ℂ Icc (-1 : ℝ) 1
  have hKcompact : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hK (z : ℂ) (hz : z ∈ K) : 0 ≤ z.re := (half_pos (Real.exp_pos L)).le.trans hz.1.1
  have hbox (t : ℝ) (ht : t ∈ Icc L R) : (Real.exp t : ℂ) ∈ interior K := by
    change (Real.exp t : ℂ) ∈ interior (Icc (Real.exp L/2) (Real.exp R+1) ×ℂ Icc (-1 : ℝ) 1)
    rw [Complex.interior_reProdIm,interior_Icc,interior_Icc]
    exact ⟨⟨(half_lt_self (Real.exp_pos L)).trans_le (Real.exp_le_exp.mpr ht.1),
      (Real.exp_le_exp.mpr ht.2).trans_lt (lt_add_one _)⟩,by simp⟩
  let B := axialStiffnessField j
  let hB := axialStiffnessField_bounded j
  let hBs := axialStiffnessField_symmetric j
  let k := axialComparisonPhase j
  let X := closure (boundedAxialPotentialResolventCurves j 0 K a 1 M W₀) ×ˢ
    closure (boundedAxialPotentialResolventCurves j k K a 1 M W₀)
  have hsub (q : Phase) := closure_mono (boundedAxialPotentialResolventCurves_subset j q hK a 1 M W₀)
  have hcompact (q : Phase) : IsCompact (closure (boundedAxialPotentialResolventCurves j q K a 1 M W₀)) :=
    (isCompact_closure_symmetricPotentialAffineResolventCurves B hB hBs q hKcompact ha zero_lt_one).of_isClosed_subset
      isClosed_closure (hsub q)
  let : CompactSpace X := isCompact_iff_compactSpace.mp ((hcompact 0).prod (hcompact k))
  let J := Icc s₀ s₁
  let I := Icc 0 H
  have hlog (s : ℝ) (hs : s ∈ J) : Real.log s ∈ Ioo L R := by
    have hp := hs₀.trans_le hs.1
    exact ⟨(sub_lt_self _ zero_lt_one).trans_le (Real.log_le_log hs₀ hs.1),
      (Real.log_le_log hp hs.2).trans_lt hR⟩
  have hJK (s : ℝ) (hs : s ∈ J) : (s : ℂ) ∈ interior K := by
    simpa only [Real.exp_log (hs₀.trans_le hs.1)] using hbox (Real.log s) (Ioo_subset_Icc_self (hlog s hs))
  let T (x : X) := extendBoundedCurve x.1.1
  let U (x : X) := extendBoundedCurve x.1.2
  have hcT (x : X) (z : ℂ) (hz : z ∈ interior K) : ContinuousAt (Function.uncurry T) (x,z) := by
    have hf : Continuous (fun p : X × ℂ => (p.1.1.1,p.2)) :=
      (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd
    exact (continuousAt_uncurry_extendBoundedCurve x.1.1 hz).tendsto.comp (hf.continuousAt (x := (x,z))).tendsto
  have hcU (x : X) (z : ℂ) (hz : z ∈ interior K) : ContinuousAt (Function.uncurry U) (x,z) := by
    have hg : Continuous (fun p : X × ℂ => (p.1.1.2,p.2)) :=
      (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd
    exact (continuousAt_uncurry_extendBoundedCurve x.1.2 hz).tendsto.comp (hg.continuousAt (x := (x,z))).tendsto
  have hprops (x : X) (s : ℝ) (hs : s ∈ J) :
      IsCompactOperator (T x s) ∧ IsCompactOperator (U x s) ∧ IsSelfAdjoint (T x s) ∧ IsSelfAdjoint (U x s) := by
    have ht := real_properties_potentialAffineResolventCurves_closure B hB hBs 0 ha zero_lt_one
      (hsub 0 x.property.1) (interior_subset (hJK s hs))
    have hu := real_properties_potentialAffineResolventCurves_closure B hB hBs k ha zero_lt_one
      (hsub k x.property.2) (interior_subset (hJK s hs))
    exact ⟨ht.1,hu.1,ht.2.1,hu.2.1⟩
  have hn (x : X) (s : ℝ) (hs : s ∈ J) (E : ℝ) (hE : E ∈ I) :
      ¬ (∀ V ∈ 𝓝 (shiftedResolventLabel E), ∀ᶠ t : ℝ in 𝓝 s, ∃ ν ∈ V, ν ≠ 0 ∧
        End.HasEigenvalue (T x t).toLinearMap ν ∧ End.HasEigenvalue (U x t).toLinearMap ν) := by
    have hp := hs₀.trans_le hs.1
    have hEa : E+1 ≤ H+1 := by linarith only [hE.2]
    have hE' : (E+1)/s ≤ (H+1)/s₀ := (div_le_div_of_nonneg_right hEa hp.le).trans
      (div_le_div_of_nonneg_left (by positivity) hs₀ hs.1)
    have hEC : (E+1)/s < C := hE'.trans_lt (lt_add_one _)
    have hCorr : (C+1)/c ≤ R-Real.log s := by
      dsimp [R]
      linarith only [Real.log_le_log hp hs.2]
    have hmul := (div_le_iff₀ hc).mp hCorr
    have hLen : (E+1)/s < c*(R - Real.log s) := by linarith only [hEC,hmul,mul_comm (R-Real.log s) c]
    have hlo : 1 ≤ E+1 := by linarith only [hE.1]
    have h := axial_limit_potential_nonpersistence_of_finite_corridor j hK ha zero_lt_one hM
      x.property.1 x.property.2 hbox hp (hlog s hs) hlo hEC hLen
    simpa only [Complex.ofReal_add,Complex.ofReal_one,shiftedResolventLabel,T,U] using h
  obtain ⟨D,γ,δ,hD,hγ,hδ,hbound⟩ := uniform_shiftedResolventNearEnergy_volume_le T U isOpen_interior J I
    isCompact_Icc isCompact_Icc hJK (fun _ h => h.1) hcT hcU
    (fun x => differentiableOn_potentialAffineResolventCurves_closure B hB hBs 0 ha zero_lt_one (hsub 0 x.property.1))
    (fun x => differentiableOn_potentialAffineResolventCurves_closure B hB hBs k ha zero_lt_one (hsub k x.property.2))
    hprops hn
  refine ⟨D,γ,δ,hD,hγ,hδ,?_⟩
  intro A hA W hAs hEll hBound hWs hW hW₀ ε hε
  have hEll' (z : ℂ) (hz : z ∈ K) : RealElliptic (affineField A B z.re) a :=
    axial_add_nonneg_elliptic A hEll j (hK z hz)
  obtain ⟨f,_,hf⟩ := exists_mem_symmetricPotentialAffineResolventCurves A B hA hB hAs hBs W hWs
    0 hKcompact ha zero_lt_one hW hEll'
  obtain ⟨g,_,hg⟩ := exists_mem_symmetricPotentialAffineResolventCurves A B hA hB hAs hBs W hWs
    k hKcompact ha zero_lt_one hW hEll'
  have hfX : f ∈ boundedAxialPotentialResolventCurves j 0 K a 1 M W₀ :=
    ⟨A,hA,W,hAs,hEll,hBound,hWs,hW,hW₀,hf⟩
  have hgX : g ∈ boundedAxialPotentialResolventCurves j k K a 1 M W₀ :=
    ⟨A,hA,W,hAs,hEll,hBound,hWs,hW,hW₀,hg⟩
  let x : X := ⟨(f,g),⟨subset_closure hfX,subset_closure hgX⟩⟩
  refine (measure_mono ?_).trans (hbound x ε hε)
  rintro s ⟨hs,hbad⟩
  unfold TwoPhaseShiftedPotentialWindowClearance at hbad
  push Not at hbad
  obtain ⟨e,he,⟨⟨e₀,he₀,hp₀⟩,⟨e₁,he₁,hp₁⟩⟩⟩ := hbad
  have hWeak : RealElliptic (affineField A B s) a := axial_add_nonneg_elliptic A hEll j (hs₀.trans_le hs.1).le
  have hWeak0 : RealElliptic (affineField A B s) 0 := by
    intro z v
    simpa only [zero_mul] using (mul_nonneg ha.le (Finset.sum_nonneg fun i _ => sq_nonneg (v i))).trans (hWeak z v)
  have hPresent (i : Phase) (e' : ℝ) (he' : PresentWithPotential (affineField A B s) W i (e'+1)) :
      0 ≤ e' ∧ End.HasEigenvalue (complexAffineResolventWithPotential A B hA hB W i s).toLinearMap
        (shiftedResolventLabel e') := by
    have hpos := shiftedPotential_energy_nonneg _ (affineField_bounded A B hA hB s) hWeak0 W hW i e' he'
    have hden : ((e'+1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (add_pos_of_nonneg_of_pos hpos zero_lt_one).ne'
    have hν := (presentWithPotential_iff_complexAffineResolvent_eigenvalue A B hA hB hBs W i s
      (e'+1) ha zero_lt_one hWeak hW hden).mp he'
    exact ⟨hpos,by simpa only [Complex.ofReal_add,Complex.ofReal_one,shiftedResolventLabel] using hν⟩
  obtain ⟨h₀,hν₀⟩ := hPresent 0 e₀ hp₀
  obtain ⟨h₁,hν₁⟩ := hPresent k e₁ hp₁
  let z : K := ⟨(s : ℂ),interior_subset (hJK s hs)⟩
  refine ⟨hs,e,he,e₀,h₀,e₁,h₁,he₀.le,he₁.le,?_,?_⟩
  · change End.HasEigenvalue (extendBoundedCurve f (s : ℂ)).toLinearMap (shiftedResolventLabel e₀)
    rw [extendBoundedCurve_apply f z,hf z]
    exact hν₀
  · change End.HasEigenvalue (extendBoundedCurve g (s : ℂ)).toLinearMap (shiftedResolventLabel e₁)
    rw [extendBoundedCurve_apply g z,hg z]
    exact hν₁

/-- Uniform power-law estimate in the original energy for bounded
self-adjoint potentials on a positive adjustment interval. -/
theorem uniform_measurable_axial_nearCollision_volume_with_bounded_potential
    (j : Fin 3) {a M V₀ s₀ s₁ H : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hV : 0 ≤ V₀)
    (hs₀ : 0 < s₀) (hH : 0 ≤ H) :
    ∃ D γ δ : ℝ, 0 < D ∧ 0 < γ ∧ 0 < δ ∧
      ∀ (A : Field) (_hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
        (∀ x i l, A x i l = A x l i) → RealElliptic A a →
        (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) → IsSelfAdjoint W → ‖W‖ ≤ V₀ →
        ∀ ε ∈ Ioo 0 δ,
          volume {s ∈ Icc s₀ s₁ | ¬ TwoPhasePotentialWindowClearance
            (affineField A (axialStiffnessField j) s) W 0 (axialComparisonPhase j) (Icc (-V₀) H) ε} ≤
            ENNReal.ofReal (D*ε^γ) := by
  obtain ⟨D,γ,δ,hD,hγ,hδ,hmeasure⟩ := uniform_measurable_axial_shiftedPotential_nearCollision_volume_below j
    (W₀ := 2*V₀+1) (s₁ := s₁) ha hM hs₀ (add_nonneg hH hV)
  refine ⟨D,γ,δ,hD,hγ,hδ,?_⟩
  intro A hA W hAs hEll hBound hWs hW ε hε
  let W' := W + ((V₀+1 : ℝ) : ℂ) • (1 : CellL2 →L[ℂ] CellL2)
  obtain ⟨hs',hc',hn'⟩ := common_shift_of_bounded_selfAdjoint_potential W hWs hW
  refine (measure_mono ?_).trans (hmeasure A hA W' hAs hEll hBound hs' hc' hn' ε hε)
  rintro s ⟨hs,hbad⟩
  refine ⟨hs,fun hclear => hbad ?_⟩
  intro E hE
  have hE' : E+V₀ ∈ Icc 0 (H+V₀) := ⟨by linarith only [hE.1],add_le_add hE.2 le_rfl⟩
  have hdist (e : ℝ) (he : |e-E| < ε) : |(e+V₀)-(E+V₀)| < ε := by
    rwa [show (e+V₀)-(E+V₀)=e-E by ring]
  have hpShift (i : Phase) (e : ℝ) (he : PresentWithPotential (affineField A (axialStiffnessField j) s) W i e) :
      PresentWithPotential (affineField A (axialStiffnessField j) s) W' i ((e+V₀)+1) := by
    simpa only [add_assoc] using
      (presentWithPotential_shift_iff (affineField A (axialStiffnessField j) s) W i e (V₀+1)).mpr he
  exact (hclear (E+V₀) hE').imp
    (fun h e he hp => h (e+V₀) (hdist e he) (hpShift 0 e hp))
    (fun h e he hp => h (e+V₀) (hdist e he) (hpShift (axialComparisonPhase j) e hp))

/-- Specialization to multiplication by a real periodic potential with a
common essential supremum bound. -/
theorem uniform_measurable_axial_nearCollision_volume_with_real_potential
    (j : Fin 3) {a M V₀ s₀ s₁ H : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hV : 0 ≤ V₀)
    (hs₀ : 0 < s₀) (hH : 0 ≤ H) :
    ∃ D γ δ : ℝ, 0 < D ∧ 0 < γ ∧ 0 < δ ∧
      ∀ (A : Field) (_hA : BoundedField A) (V : Cell → ℝ) (hVb : BoundedPotential V),
        (∀ x i l, A x i l = A x l i) → RealElliptic A a →
        (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) → (∀ᵐ x : Cell ∂volume, |V x| ≤ V₀) →
        ∀ ε ∈ Ioo 0 δ,
          volume {s ∈ Icc s₀ s₁ | ¬ TwoPhasePotentialWindowClearance (affineField A (axialStiffnessField j) s)
            (potentialOperator V hVb) 0 (axialComparisonPhase j) (Icc (-V₀) H) ε} ≤
            ENNReal.ofReal (D*ε^γ) := by
  obtain ⟨D,γ,δ,hD,hγ,hδ,hmeasure⟩ := uniform_measurable_axial_nearCollision_volume_with_bounded_potential
    j (s₁ := s₁) ha hM hV hs₀ hH
  exact ⟨D,γ,δ,hD,hγ,hδ,fun A hA V hVb hAs hEll hBound hV₀ =>
    hmeasure A hA (potentialOperator V hVb) hAs hEll hBound (potentialOperator_isSelfAdjoint V hVb)
      (potentialOperator_norm_le_of_ae_bound V hVb hV hV₀)⟩

end PeriodicAcoustic
