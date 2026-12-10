import PeriodicAcoustic.UniformAxialLimitNearCollision

/-! The quantitative axial limit estimate applies to the actual weak real
fibres of all bounded measurable bases with a common ellipticity floor. -/

noncomputable section

open Set Filter Module MeasureTheory UnitAddTorus
open scoped Topology BoundedContinuousFunction

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

set_option maxHeartbeats 850000 in
/-- Uniform power-law bound on the measure of adjustments where the two
real phases fail to have clearance ε somewhere in a bounded energy window.
The constants depend on the common ellipticity and entry bounds, the
adjustment interval and the energy window. -/
theorem uniform_measurable_axial_nearCollision_volume_below (j : Fin 3) {a M s₀ s₁ H : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M) (hs₀ : 0 < s₀) (hH : 0 ≤ H) :
    ∃ D γ δ : ℝ, 0 < D ∧ 0 < γ ∧ 0 < δ ∧
      ∀ A : Field, BoundedField A → (∀ x i l, A x i l = A x l i) → RealElliptic A a →
        (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) → ∀ ε ∈ Ioo 0 δ,
          volume {s ∈ Icc s₀ s₁ | ¬ TwoPhaseWindowClearance (affineField A (axialStiffnessField j) s)
            0 (axialComparisonPhase j) (Icc 0 H) ε} ≤ ENNReal.ofReal (D * ε^γ) := by
  let c := axialLimitCommonDriftRate a M
  have hc : 0 < c := axialLimitCommonDriftRate_pos a M
  let C := (H+1)/s₀+1
  let L := Real.log s₀-1
  let U := Real.log s₁+(C+1)/c
  have hC : 0 < C := by dsimp [C]; positivity
  have hU : Real.log s₁ < U := lt_add_of_pos_right _ (div_pos (by linarith) hc)
  let K : Set ℂ := Icc (Real.exp L/2) (Real.exp U+1) ×ℂ Icc (-1 : ℝ) 1
  have hKcompact : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hK (z : ℂ) (hz : z ∈ K) : 0 ≤ z.re := (half_pos (Real.exp_pos L)).le.trans hz.1.1
  have hbox (t : ℝ) (ht : t ∈ Icc L U) : (Real.exp t : ℂ) ∈ interior K := by
    change (Real.exp t : ℂ) ∈ interior (Icc (Real.exp L/2) (Real.exp U+1) ×ℂ Icc (-1 : ℝ) 1)
    rw [Complex.interior_reProdIm,interior_Icc,interior_Icc]
    exact ⟨⟨(half_lt_self (Real.exp_pos L)).trans_le (Real.exp_le_exp.mpr ht.1),
      (Real.exp_le_exp.mpr ht.2).trans_lt (lt_add_one _)⟩,by simp⟩
  have hlog (s : ℝ) (hs : s ∈ Icc s₀ s₁) : 0 < s ∧ Real.log s ∈ Ioo L U := by
    have hp := hs₀.trans_le hs.1
    exact ⟨hp,(sub_lt_self _ zero_lt_one).trans_le (Real.log_le_log hs₀ hs.1),
      (Real.log_le_log hp hs.2).trans_lt hU⟩
  have hcorr (s : ℝ) (hs : s ∈ Icc s₀ s₁) (E : ℝ) (hE : E ∈ Icc 0 H) :
      (E+1)/s < C ∧ (E+1)/s < c*(U-Real.log s) := by
    have hp := (hlog s hs).1
    have hEa : E+1 ≤ H+1 := by linarith only [hE.2]
    have hE' : (E+1)/s ≤ (H+1)/s₀ :=
      (div_le_div_of_nonneg_right hEa hp.le).trans
        (div_le_div_of_nonneg_left (by positivity) hs₀ hs.1)
    have hEC : (E+1)/s < C := hE'.trans_lt (lt_add_one _)
    have hD : (C+1)/c ≤ U-Real.log s := by
      dsimp [U]
      linarith only [Real.log_le_log hp hs.2]
    have hmul := (div_le_iff₀ hc).mp hD
    exact ⟨hEC,by linarith only [hEC,hmul,mul_comm (U-Real.log s) c]⟩
  obtain ⟨D,γ,δ,hD,hγ,hδ,hbound⟩ := uniform_axial_limit_nearEnergy_volume_le j hKcompact hK ha hM
    (Icc s₀ s₁) (Icc 0 H) isCompact_Icc isCompact_Icc hbox hlog (fun _ he => he.1) hcorr
  refine ⟨D,γ,δ,hD,hγ,hδ,?_⟩
  intro A hA hAs hEll hBound ε hε
  let B := axialStiffnessField j
  let hB := axialStiffnessField_bounded j
  let hBs := axialStiffnessField_symmetric j
  let k := axialComparisonPhase j
  have hEll' (z : ℂ) (hz : z ∈ K) : RealElliptic (affineField A B z.re) a :=
    axial_add_nonneg_elliptic A hEll j (hK z hz)
  obtain ⟨f,_,hf⟩ := exists_mem_symmetricAffineResolventCurves A B hA hB hAs hBs 0 hKcompact ha hEll'
  obtain ⟨g,_,hg⟩ := exists_mem_symmetricAffineResolventCurves A B hA hB hAs hBs k hKcompact ha hEll'
  let y : axialLimitResolventPairs j K a M := ⟨(f,g),
    ⟨subset_closure ⟨A,hA,hAs,hEll,hBound,hf⟩,subset_closure ⟨A,hA,hAs,hEll,hBound,hg⟩⟩⟩
  refine (measure_mono ?_).trans (hbound y ε hε)
  rintro s ⟨hs,hbad⟩
  unfold TwoPhaseWindowClearance at hbad
  push Not at hbad
  obtain ⟨e,he,⟨⟨e₀,he₀,hp₀⟩,⟨e₁,he₁,hp₁⟩⟩⟩ := hbad
  have hp := (hlog s hs).1
  have hsK : (s : ℂ) ∈ K := interior_subset (by
    simpa only [Real.exp_log hp] using hbox _ (Ioo_subset_Icc_self (hlog s hs).2))
  have hWeak : RealElliptic (affineField A B s) a := axial_add_nonneg_elliptic A hEll j hp.le
  let z : K := ⟨(s : ℂ),hsK⟩
  have hEval (i : Phase) (w : K →ᵇ (CellL2 →L[ℂ] CellL2))
      (hw : w z = complexAffineResolvent A B hA hB i (z : ℂ)) :
      extendBoundedCurve w s = fibreResolvent (affineField A B s) (affineField_bounded A B hA hB s)
        a ha hWeak i := by
    rw [extendBoundedCurve_apply w z,hw,complexAffineResolvent_real A B hA hB i s ha hWeak]
  have hPresent (i : Phase) (u : ℝ) (hu : Present (affineField A B s) i u) :
      0 ≤ u ∧ End.HasEigenvalue (fibreResolvent _ (affineField_bounded A B hA hB s) a ha hWeak i).toLinearMap
        (shiftedResolventLabel u) := by
    have hpos := present_nonneg ha.le (affineField_bounded A B hA hB s) hWeak hu
    have hden : (u : ℂ)+1 ≠ 0 := by exact_mod_cast (add_pos_of_nonneg_of_pos hpos zero_lt_one).ne'
    exact ⟨hpos,(present_iff_fibreResolvent_eigenvalue _ _ a ha hWeak i u hden).mp hu⟩
  obtain ⟨h₀,hν₀⟩ := hPresent 0 e₀ hp₀
  obtain ⟨h₁,hν₁⟩ := hPresent k e₁ hp₁
  refine ⟨hs,e,he,e₀,h₀,e₁,h₁,he₀.le,he₁.le,?_,?_⟩
  · change End.HasEigenvalue (extendBoundedCurve f (s : ℂ)).toLinearMap (shiftedResolventLabel e₀)
    rw [hEval 0 f (hf z)]
    exact hν₀
  · change End.HasEigenvalue (extendBoundedCurve g (s : ℂ)).toLinearMap (shiftedResolventLabel e₁)
    rw [hEval k g (hg z)]
    exact hν₁

end PeriodicAcoustic
