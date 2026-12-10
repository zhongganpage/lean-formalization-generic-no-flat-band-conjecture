import PeriodicAcoustic.PhysicalAxialClearanceProfile

/-! Near-collision measures and clearance profiles depend only on the
almost-everywhere class of the principal coefficient. -/

noncomputable section

open Set Filter MeasureTheory UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

theorem twoPhasePotentialWindowClearance_congr_ae {A B : Field} (hAB : A =ᵐ[volume] B)
    (W : CellL2 →L[ℂ] CellL2) (k l : Phase) (I : Set ℝ) (r : ℝ) :
    TwoPhasePotentialWindowClearance A W k l I r ↔ TwoPhasePotentialWindowClearance B W k l I r := by
  simp only [TwoPhasePotentialWindowClearance,presentWithPotential_congr_ae hAB]

private theorem axialPotentialClearanceFailure_congr_ae {A B : Field} (hAB : A =ᵐ[volume] B)
    (j : Fin 3) (W : CellL2 →L[ℂ] CellL2) (J I : Set ℝ) (r : ℝ) :
    {s ∈ J | ¬ TwoPhasePotentialWindowClearance (affineField A (axialStiffnessField j) s)
      W 0 (axialComparisonPhase j) I r} =
    {s ∈ J | ¬ TwoPhasePotentialWindowClearance (affineField B (axialStiffnessField j) s)
      W 0 (axialComparisonPhase j) I r} := by
  ext s
  have hab := affineField_congr_ae hAB (EventuallyEq.rfl (f := axialStiffnessField j)) s
  simp only [mem_ofPred_eq,twoPhasePotentialWindowClearance_congr_ae hab]

/-- The compact physical power bound applies with symmetry and ellipticity
imposed simultaneously almost everywhere. -/
theorem uniform_ae_measurable_axial_nearCollision_volume_on_admissible_compact_with_bounded_potential
    (j : Fin 3) {a M V₀ H : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hV₀ : 0 ≤ V₀)
    (J I : Set ℝ) (hJ : IsCompact J) (hJadm : J ⊆ Ioi (-a)) (hI : I ⊆ Iic H) :
    ∃ D γ δ : ℝ, 0 < D ∧ 0 < γ ∧ 0 < δ ∧
      ∀ (A : Field) (_hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
        (∀ᵐ x : Cell ∂volume, ∀ i l, A x i l = A x l i) →
        (∀ᵐ x : Cell ∂volume, ∀ v : Phase,
          a * (∑ i, v i ^ 2) ≤ ∑ i, ∑ l, A x i l * (v i*v l)) →
        (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) → IsSelfAdjoint W → ‖W‖ ≤ V₀ →
        ∀ ε ∈ Ioo 0 δ,
          volume {s ∈ J | ¬ TwoPhasePotentialWindowClearance (affineField A (axialStiffnessField j) s)
            W 0 (axialComparisonPhase j) I ε} ≤ ENNReal.ofReal (D*ε^γ) := by
  obtain ⟨D,γ,δ,hD,hγ,hδ,hmeasure⟩ :=
    uniform_measurable_axial_nearCollision_volume_on_admissible_compact_with_bounded_potential
      j ha hM hV₀ J I hJ hJadm hI
  refine ⟨D,γ,δ,hD,hγ,hδ,?_⟩
  intro A hA W hAs hEll hBound hWs hW ε hε
  obtain ⟨B,hAB,hB,hBs,hBell,hBbound⟩ := hA.exists_symmetric_elliptic_representative hAs hEll hBound
  rw [axialPotentialClearanceFailure_congr_ae hAB j W J I ε]
  exact hmeasure B hB W hBs hBell (fun i l => Eventually.of_forall fun x => hBbound x i l) hWs hW ε hε

/-- The almost-everywhere compact power bound for pure divergence. -/
theorem uniform_ae_measurable_axial_nearCollision_volume_on_admissible_compact
    (j : Fin 3) {a M H : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (J I : Set ℝ) (hJ : IsCompact J) (hJadm : J ⊆ Ioi (-a)) (hI : I ⊆ Iic H) :
    ∃ D γ δ : ℝ, 0 < D ∧ 0 < γ ∧ 0 < δ ∧
      ∀ (A : Field) (_hA : BoundedField A),
        (∀ᵐ x : Cell ∂volume, ∀ i l, A x i l = A x l i) →
        (∀ᵐ x : Cell ∂volume, ∀ v : Phase,
          a * (∑ i, v i ^ 2) ≤ ∑ i, ∑ l, A x i l * (v i*v l)) →
        (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) → ∀ ε ∈ Ioo 0 δ,
          volume {s ∈ J | ¬ TwoPhaseWindowClearance (affineField A (axialStiffnessField j) s)
            0 (axialComparisonPhase j) I ε} ≤ ENNReal.ofReal (D*ε^γ) := by
  obtain ⟨D,γ,δ,hD,hγ,hδ,hmeasure⟩ :=
    uniform_ae_measurable_axial_nearCollision_volume_on_admissible_compact_with_bounded_potential
      j (V₀ := 0) ha hM le_rfl J I hJ hJadm hI
  refine ⟨D,γ,δ,hD,hγ,hδ,fun A hA hAs hEll hBound ε hε => ?_⟩
  simpa [TwoPhasePotentialWindowClearance,TwoPhaseWindowClearance,PresentWithPotential,Present] using
    hmeasure A hA 0 hAs hEll hBound (by simp) (by simp) ε hε

/-- The almost-everywhere compact power bound for a bounded real multiplication potential. -/
theorem uniform_ae_measurable_axial_nearCollision_volume_on_admissible_compact_with_real_potential
    (j : Fin 3) {a M V₀ H : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hV₀ : 0 ≤ V₀)
    (J I : Set ℝ) (hJ : IsCompact J) (hJadm : J ⊆ Ioi (-a)) (hI : I ⊆ Iic H) :
    ∃ D γ δ : ℝ, 0 < D ∧ 0 < γ ∧ 0 < δ ∧
      ∀ (A : Field) (_hA : BoundedField A) (V : Cell → ℝ) (hV : BoundedPotential V),
        (∀ᵐ x : Cell ∂volume, ∀ i l, A x i l = A x l i) →
        (∀ᵐ x : Cell ∂volume, ∀ v : Phase,
          a * (∑ i, v i ^ 2) ≤ ∑ i, ∑ l, A x i l * (v i*v l)) →
        (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) → (∀ᵐ x : Cell ∂volume, |V x| ≤ V₀) →
        ∀ ε ∈ Ioo 0 δ,
          volume {s ∈ J | ¬ TwoPhasePotentialWindowClearance (affineField A (axialStiffnessField j) s)
            (potentialOperator V hV) 0 (axialComparisonPhase j) I ε} ≤ ENNReal.ofReal (D*ε^γ) := by
  obtain ⟨D,γ,δ,hD,hγ,hδ,hmeasure⟩ :=
    uniform_ae_measurable_axial_nearCollision_volume_on_admissible_compact_with_bounded_potential
      j ha hM hV₀ J I hJ hJadm hI
  exact ⟨D,γ,δ,hD,hγ,hδ,fun A hA V hV hAs hEll hBound hVb =>
    hmeasure A hA (potentialOperator V hV) hAs hEll hBound (potentialOperator_isSelfAdjoint V hV)
      (potentialOperator_norm_le_of_ae_bound V hV hV₀ hVb)⟩

/-- One common profile works for almost-everywhere symmetric and elliptic
bases with bounded self-adjoint zero-order terms. -/
theorem uniform_ae_measurable_axial_clearance_profile_with_bounded_potential
    (j : Fin 3) {a M V₀ B : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hV₀ : 0 ≤ V₀) (hB : 0 < B)
    (J : Set ℝ) (hJ : IsCompact J) (hJadm : J ⊆ Ioi (-a))
    (I : ℕ → Set ℝ) (H : ℕ → ℝ) (hI : ∀ n, I n ⊆ Iic (H n)) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n ∧ ε n ≤ 1) ∧
      ∀ (A : Field) (_hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
        (∀ᵐ x : Cell ∂volume, ∀ i l, A x i l = A x l i) →
        (∀ᵐ x : Cell ∂volume, ∀ v : Phase,
          a * (∑ i, v i ^ 2) ≤ ∑ i, ∑ l, A x i l * (v i*v l)) →
        (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) → IsSelfAdjoint W → ‖W‖ ≤ V₀ →
        volume (⋃ n, {s ∈ J | ¬ TwoPhasePotentialWindowClearance
          (affineField A (axialStiffnessField j) s) W 0 (axialComparisonPhase j) (I n) (ε n)}) ≤
            ENNReal.ofReal B := by
  obtain ⟨ε,hε,hmeasure⟩ := uniform_measurable_axial_clearance_profile_with_bounded_potential
    j ha hM hV₀ hB J hJ hJadm I H hI
  refine ⟨ε,hε,?_⟩
  intro A hA W hAs hEll hBound hWs hW
  obtain ⟨B',hAB,hB',hBs,hBell,hBbound⟩ := hA.exists_symmetric_elliptic_representative hAs hEll hBound
  simp_rw [axialPotentialClearanceFailure_congr_ae hAB j W J]
  exact hmeasure B' hB' W hBs hBell (fun i l => Eventually.of_forall fun x => hBbound x i l) hWs hW

/-- The almost-everywhere clearance profile for pure divergence. -/
theorem uniform_ae_measurable_axial_clearance_profile
    (j : Fin 3) {a M B : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hB : 0 < B)
    (J : Set ℝ) (hJ : IsCompact J) (hJadm : J ⊆ Ioi (-a))
    (I : ℕ → Set ℝ) (H : ℕ → ℝ) (hI : ∀ n, I n ⊆ Iic (H n)) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n ∧ ε n ≤ 1) ∧
      ∀ (A : Field) (_hA : BoundedField A),
        (∀ᵐ x : Cell ∂volume, ∀ i l, A x i l = A x l i) →
        (∀ᵐ x : Cell ∂volume, ∀ v : Phase,
          a * (∑ i, v i ^ 2) ≤ ∑ i, ∑ l, A x i l * (v i*v l)) →
        (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) →
        volume (⋃ n, {s ∈ J | ¬ TwoPhaseWindowClearance
          (affineField A (axialStiffnessField j) s) 0 (axialComparisonPhase j) (I n) (ε n)}) ≤
            ENNReal.ofReal B := by
  obtain ⟨ε,hε,hmeasure⟩ := uniform_ae_measurable_axial_clearance_profile_with_bounded_potential
    j (V₀ := 0) ha hM le_rfl hB J hJ hJadm I H hI
  refine ⟨ε,hε,fun A hA hAs hEll hBound => ?_⟩
  simpa [TwoPhasePotentialWindowClearance,TwoPhaseWindowClearance,PresentWithPotential,Present] using
    hmeasure A hA 0 hAs hEll hBound (by simp) (by simp)

/-- The common profile for bounded measurable real multiplication potentials. -/
theorem uniform_ae_measurable_axial_clearance_profile_with_real_potential
    (j : Fin 3) {a M V₀ B : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hV₀ : 0 ≤ V₀) (hB : 0 < B)
    (J : Set ℝ) (hJ : IsCompact J) (hJadm : J ⊆ Ioi (-a))
    (I : ℕ → Set ℝ) (H : ℕ → ℝ) (hI : ∀ n, I n ⊆ Iic (H n)) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n ∧ ε n ≤ 1) ∧
      ∀ (A : Field) (_hA : BoundedField A) (V : Cell → ℝ) (hV : BoundedPotential V),
        (∀ᵐ x : Cell ∂volume, ∀ i l, A x i l = A x l i) →
        (∀ᵐ x : Cell ∂volume, ∀ v : Phase,
          a * (∑ i, v i ^ 2) ≤ ∑ i, ∑ l, A x i l * (v i*v l)) →
        (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) → (∀ᵐ x : Cell ∂volume, |V x| ≤ V₀) →
        volume (⋃ n, {s ∈ J | ¬ TwoPhasePotentialWindowClearance
          (affineField A (axialStiffnessField j) s) (potentialOperator V hV) 0 (axialComparisonPhase j)
            (I n) (ε n)}) ≤ ENNReal.ofReal B := by
  obtain ⟨ε,hε,hmeasure⟩ := uniform_ae_measurable_axial_clearance_profile_with_bounded_potential
    j ha hM hV₀ hB J hJ hJadm I H hI
  exact ⟨ε,hε,fun A hA V hV hAs hEll hBound hVb =>
    hmeasure A hA (potentialOperator V hV) hAs hEll hBound (potentialOperator_isSelfAdjoint V hV)
      (potentialOperator_norm_le_of_ae_bound V hV hV₀ hVb)⟩

end PeriodicAcoustic
