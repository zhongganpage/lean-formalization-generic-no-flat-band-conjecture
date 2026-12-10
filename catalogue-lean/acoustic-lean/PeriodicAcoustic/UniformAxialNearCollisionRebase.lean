import PeriodicAcoustic.UniformMeasurableAxialPotentialNearCollision

/-! Translate compact admissible adjustment sets to positive adjustments.
Lebesgue measure and the weak fibre equation are invariant under this
translation, so the physical power bound transfers to the full domain. -/

noncomputable section

open Set Filter MeasureTheory UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

private theorem axialNearCollision_floor_of_lower_adjustment (A : Field) (j : Fin 3) {a q s : ℝ}
    (hq : 0 ≤ q) (hEll : RealElliptic A a) (hs : -q ≤ s) :
    RealElliptic (affineField A (axialStiffnessField j) s) (a-q) := by
  intro x v
  simp only [affineField,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,
    axialStiffnessField_real_pairing]
  have hsingle : (v j)^2 ≤ ∑ i, v i^2 :=
    Finset.single_le_sum (fun i _ => sq_nonneg (v i)) (Finset.mem_univ j)
  have hcompare := mul_le_mul_of_nonpos_left hsingle (neg_nonpos.mpr hq)
  linarith only [hEll x v,hcompare,mul_le_mul_of_nonneg_right hs (sq_nonneg (v j)),
    sub_mul a q (∑ i, v i^2)]

set_option maxHeartbeats 950000 in
/-- Uniform power-law measure bound on a compact subset of the whole
common axial ellipticity half-line, with an arbitrary bounded-above
energy set and bounded self-adjoint potentials. -/
theorem uniform_measurable_axial_nearCollision_volume_on_admissible_compact_with_bounded_potential
    (j : Fin 3) {a M V₀ H : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hV₀ : 0 ≤ V₀)
    (J I : Set ℝ) (hJ : IsCompact J) (hJadm : J ⊆ Ioi (-a)) (hI : I ⊆ Iic H) :
    ∃ D γ δ : ℝ, 0 < D ∧ 0 < γ ∧ 0 < δ ∧
      ∀ (A : Field) (_hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
        (∀ x i l, A x i l = A x l i) → RealElliptic A a →
        (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) → IsSelfAdjoint W → ‖W‖ ≤ V₀ →
        ∀ ε ∈ Ioo 0 δ,
          volume {s ∈ J | ¬ TwoPhasePotentialWindowClearance (affineField A (axialStiffnessField j) s)
            W 0 (axialComparisonPhase j) I ε} ≤ ENNReal.ofReal (D*ε^γ) := by
  rcases J.eq_empty_or_nonempty with rfl | hne
  · refine ⟨1,1,1,zero_lt_one,zero_lt_one,zero_lt_one,fun A hA W hAs hEll hBound hWs hW ε hε => ?_⟩
    simp
  obtain ⟨s₀,hs₀⟩ := hJ.exists_isLeast hne
  obtain ⟨s₁,hs₁⟩ := hJ.exists_isGreatest hne
  have hs₀a : -a < s₀ := hJadm hs₀.1
  have hmax : max 0 (-s₀) < a := max_lt ha (by linarith only [hs₀a])
  let q := (max 0 (-s₀)+a)/2
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hqa : q < a := by dsimp [q]; linarith only [hmax]
  have hqs : -q < s₀ := by
    dsimp [q]
    linarith only [hmax,le_max_right (0 : ℝ) (-s₀)]
  have hs₀q : 0 < s₀+q := by linarith only [hqs]
  let H' := max H 0
  obtain ⟨D,γ,δ,hD,hγ,hδ,hmeasure⟩ := uniform_measurable_axial_nearCollision_volume_with_bounded_potential j
    (a := a-q) (M := M+q) (s₁ := s₁+q) (sub_pos.mpr hqa) (add_nonneg hM hq) hV₀ hs₀q (le_max_right H 0)
  refine ⟨D,γ,δ,hD,hγ,hδ,?_⟩
  intro A hA W hAs hEll hBound hWs hW ε hε
  let K := axialStiffnessField j
  let k := axialComparisonPhase j
  let A' := affineField A K (-q)
  have hA' : BoundedField A' := affineField_bounded A K hA (axialStiffnessField_bounded j) _
  have hAs' (x : Cell) (i l : Fin 3) : A' x i l = A' x l i := by
    simp only [A',K,affineField,hAs x i l,axialStiffnessField_symmetric j x i l]
  have hEll' : RealElliptic A' (a-q) := axialNearCollision_floor_of_lower_adjustment A j hq hEll le_rfl
  have hK (x : Cell) (i l : Fin 3) : |K x i l| ≤ 1 := by
    by_cases hi : i = j <;> by_cases hl : l = j <;> simp [K,axialStiffnessField,hi,hl]
  have hBound' (i l : Fin 3) : ∀ᵐ x : Cell ∂volume, |A' x i l| ≤ M+q := by
    filter_upwards [hBound i l] with x hx
    calc
      |A' x i l| ≤ |A x i l|+|(-q)*K x i l| := abs_add_le _ _
      _ ≤ M+q := add_le_add hx (by
        rw [abs_mul,abs_neg,abs_of_nonneg hq]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hK x i l) hq)
  let S := {s ∈ J | ¬ TwoPhasePotentialWindowClearance (affineField A K s) W 0 k I ε}
  let T := {s ∈ Icc (s₀+q) (s₁+q) |
    ¬ TwoPhasePotentialWindowClearance (affineField A' K s) W 0 k (Icc (-V₀) H') ε}
  have hsub : S ⊆ (fun s : ℝ => s+q) ⁻¹' T := by
    rintro s ⟨hs,hbad⟩
    have hs' : s+q ∈ Icc (s₀+q) (s₁+q) := ⟨by linarith only [hs₀.2 hs],by linarith only [hs₁.2 hs]⟩
    refine ⟨hs',fun hclear => hbad ?_⟩
    have hEllS : RealElliptic (affineField A K s) (a-q) :=
      axialNearCollision_floor_of_lower_adjustment A j hq hEll (hqs.le.trans (hs₀.2 hs))
    have hEllS0 : RealElliptic (affineField A K s) 0 := by
      intro x v
      simpa only [zero_mul] using (mul_nonneg (sub_nonneg.mpr hqa.le)
        (Finset.sum_nonneg fun i _ => sq_nonneg (v i))).trans (hEllS x v)
    have htranslate (i : Phase) (e : ℝ) : PresentWithPotential (affineField A K s) W i e →
        PresentWithPotential (affineField A' K (s+q)) W i e :=
      (presentWithPotential_axial_rebase_iff A W j i q s e).mpr
    intro E hE
    by_cases hlo : -V₀ ≤ E
    · exact (hclear E ⟨hlo,(hI hE).trans (le_max_left _ _)⟩).imp
        (fun h e he hp => h e he (htranslate 0 e hp)) (fun h e he hp => h e he (htranslate k e hp))
    · have hV : -V₀ ∈ Icc (-V₀) H' := ⟨le_rfl,(neg_nonpos.mpr hV₀).trans (le_max_right _ _)⟩
      have hlower (i : Phase) (e : ℝ) (hp : PresentWithPotential (affineField A K s) W i e) : -V₀ ≤ e :=
        presentWithPotential_lower_bound _ (affineField_bounded A K hA (axialStiffnessField_bounded j) s)
          hEllS0 W hW i e hp
      have hdist (e : ℝ) (he : |e-E| < ε) (heV : -V₀ ≤ e) : |e-(-V₀)| < ε := by
        rw [abs_of_nonneg (sub_nonneg.mpr (heV.trans' (le_of_not_ge hlo)))] at he
        rw [abs_of_nonneg (sub_nonneg.mpr heV)]
        exact (sub_le_sub_left (le_of_not_ge hlo) _).trans_lt he
      exact (hclear (-V₀) hV).imp
        (fun h e he hp => h e (hdist e he (hlower 0 e hp)) (htranslate 0 e hp))
        (fun h e he hp => h e (hdist e he (hlower k e hp)) (htranslate k e hp))
  calc
    volume S ≤ volume ((fun s : ℝ => s+q) ⁻¹' T) := measure_mono hsub
    _ = volume T := measure_preimage_add_right volume q T
    _ ≤ ENNReal.ofReal (D*ε^γ) := hmeasure A' hA' W hAs' hEll' hBound' hWs hW ε hε

/-- The same compact admissible estimate for the pure divergence operator. -/
theorem uniform_measurable_axial_nearCollision_volume_on_admissible_compact
    (j : Fin 3) {a M H : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (J I : Set ℝ) (hJ : IsCompact J) (hJadm : J ⊆ Ioi (-a)) (hI : I ⊆ Iic H) :
    ∃ D γ δ : ℝ, 0 < D ∧ 0 < γ ∧ 0 < δ ∧
      ∀ (A : Field) (_hA : BoundedField A), (∀ x i l, A x i l = A x l i) → RealElliptic A a →
        (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) → ∀ ε ∈ Ioo 0 δ,
          volume {s ∈ J | ¬ TwoPhaseWindowClearance (affineField A (axialStiffnessField j) s)
            0 (axialComparisonPhase j) I ε} ≤ ENNReal.ofReal (D*ε^γ) := by
  obtain ⟨D,γ,δ,hD,hγ,hδ,hmeasure⟩ :=
    uniform_measurable_axial_nearCollision_volume_on_admissible_compact_with_bounded_potential
      j (V₀ := 0) ha hM le_rfl J I hJ hJadm hI
  refine ⟨D,γ,δ,hD,hγ,hδ,?_⟩
  intro A hA hAs hEll hBound ε hε
  simpa [TwoPhasePotentialWindowClearance,TwoPhaseWindowClearance,PresentWithPotential,Present] using
    hmeasure A hA 0 hAs hEll hBound (by simp) (by simp) ε hε

/-- The compact admissible estimate for a bounded real multiplication potential. -/
theorem uniform_measurable_axial_nearCollision_volume_on_admissible_compact_with_real_potential
    (j : Fin 3) {a M V₀ H : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hV₀ : 0 ≤ V₀)
    (J I : Set ℝ) (hJ : IsCompact J) (hJadm : J ⊆ Ioi (-a)) (hI : I ⊆ Iic H) :
    ∃ D γ δ : ℝ, 0 < D ∧ 0 < γ ∧ 0 < δ ∧
      ∀ (A : Field) (_hA : BoundedField A) (V : Cell → ℝ) (hV : BoundedPotential V),
        (∀ x i l, A x i l = A x l i) → RealElliptic A a →
        (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) → (∀ᵐ x : Cell ∂volume, |V x| ≤ V₀) →
        ∀ ε ∈ Ioo 0 δ,
          volume {s ∈ J | ¬ TwoPhasePotentialWindowClearance (affineField A (axialStiffnessField j) s)
            (potentialOperator V hV) 0 (axialComparisonPhase j) I ε} ≤ ENNReal.ofReal (D*ε^γ) := by
  obtain ⟨D,γ,δ,hD,hγ,hδ,hmeasure⟩ :=
    uniform_measurable_axial_nearCollision_volume_on_admissible_compact_with_bounded_potential
      j ha hM hV₀ J I hJ hJadm hI
  exact ⟨D,γ,δ,hD,hγ,hδ,fun A hA V hV hAs hEll hBound hVb =>
    hmeasure A hA (potentialOperator V hV) hAs hEll hBound (potentialOperator_isSelfAdjoint V hV)
      (potentialOperator_norm_le_of_ae_bound V hV hV₀ hVb)⟩

end PeriodicAcoustic
