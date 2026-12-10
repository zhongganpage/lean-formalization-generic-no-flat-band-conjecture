import PeriodicAcoustic.AEPhysicalAxialClearanceProfile
import PeriodicAcoustic.UniformRationalKernelNearCollision

/-! Almost-everywhere constraints suffice on compact signed scale windows. -/

noncomputable section

open Set Filter MeasureTheory Matrix
open scoped BigOperators ENat

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- A pointwise representative can preserve the ellipticity floor at an
arbitrary reference scale and the original essential entry bound. -/
theorem BoundedField.exists_affine_symmetric_elliptic_representative
    {A B : Field} (hA : BoundedField A) (hB : BoundedField B)
    (hBs : ∀ x i j, B x i j = B x j i) {t a M : ℝ}
    (hAs : ∀ᵐ x : Cell ∂volume, ∀ i j, A x i j = A x j i)
    (hEll : ∀ᵐ x : Cell ∂volume, ∀ v : Phase,
      a * (∑ i, v i ^ 2) ≤ ∑ i, ∑ j, affineField A B t x i j * (v i * v j))
    (hBound : ∀ i j, ∀ᵐ x : Cell ∂volume, |A x i j| ≤ M) :
    ∃ A' : Field, A =ᵐ[volume] A' ∧ BoundedField A' ∧
      (∀ x i j, A' x i j = A' x j i) ∧ RealElliptic (affineField A' B t) a ∧
      (∀ i j, ∀ᵐ x : Cell ∂volume, |A' x i j| ≤ M) := by
  have hAt : BoundedField (affineField A B t) := affineField_bounded A B hA hB t
  have hAt_sym : ∀ᵐ x : Cell ∂volume, ∀ i j,
      affineField A B t x i j = affineField A B t x j i := hAs.mono fun x hx i j => by
    simp only [affineField,hx i j,hBs x i j]
  obtain ⟨_,hAtBound⟩ := hAt.bound
  obtain ⟨C,hC,_,hCs,hCe,_⟩ := hAt.exists_symmetric_elliptic_representative hAt_sym hEll hAtBound
  let A' := affineField C B (-t)
  have hundo (X : Field) (u : ℝ) : affineField (affineField X B u) B (-u) = X := by
    rw [affineField_translate,add_neg_cancel]
    funext x i j
    simp [affineField]
  have hAA' : A =ᵐ[volume] A' := by
    simpa only [A',hundo] using affineField_congr_ae hC (EventuallyEq.rfl (f := B)) (-t)
  refine ⟨A',hAA',hA.congr_ae hAA',?_,?_,?_⟩
  · intro x i j
    simp only [A',affineField,hCs x i j,hBs x i j]
  · change RealElliptic (affineField (affineField C B (-t)) B t) a
    have hback := hundo C (-t)
    rw [neg_neg] at hback
    simpa only [hback] using hCe
  · intro i j
    filter_upwards [hAA',hBound i j] with x hx hb
    rwa [← hx]

/-- The compact near-collision power law for essentially bounded fields
with simultaneous almost-everywhere symmetry and shifted ellipticity. -/
theorem uniform_ae_rationalKernel_nearCollision_on_admissible_compact_with_bounded_potential
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.PosSemidef) (hQ₀ : Q ≠ 0)
    (hker : HasRationalKernel Q) (k₀ : Phase) (O : Set Phase) (hO : IsOpen O) (hO₀ : O.Nonempty) :
    ∃ k ∈ O, ∀ {a M V₀ t H : ℝ}, 0 < a → 0 ≤ M → 0 ≤ V₀ →
      ∀ (J I : Set ℝ), IsCompact J → J ⊆ Ioi t → I ⊆ Iic H →
        let B := constantIncrementField Q hQ
        ∃ D γ δ : ℝ, 0 < D ∧ 0 < γ ∧ 0 < δ ∧
          ∀ (A : Field) (_hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
            (∀ᵐ x : Cell ∂volume, ∀ i j, A x i j = A x j i) →
            (∀ᵐ x : Cell ∂volume, ∀ v : Phase,
              a * (∑ i, v i ^ 2) ≤ ∑ i, ∑ j, affineField A B t x i j * (v i * v j)) →
            (∀ i j, ∀ᵐ x : Cell ∂volume, |A x i j| ≤ M) → IsSelfAdjoint W → ‖W‖ ≤ V₀ →
            ∀ ε ∈ Ioo 0 δ,
              volume {s ∈ J | ¬ TwoPhasePotentialWindowClearance (affineField A B s) W k₀ k I ε} ≤
                ENNReal.ofReal (D*ε^γ) := by
  obtain ⟨k,hk,hnear⟩ :=
    uniform_rationalKernel_nearCollision_on_admissible_compact_with_bounded_potential Q hQ hQ₀ hker k₀ O hO hO₀
  refine ⟨k,hk,?_⟩
  intro a M V₀ t H ha hM hV₀ J I hJ hJt hI
  obtain ⟨D,γ,δ,hD,hγ,hδ,hmeasure⟩ := hnear ha hM hV₀ J I hJ hJt hI
  refine ⟨D,γ,δ,hD,hγ,hδ,?_⟩
  intro A hA W hAs hEll hBound hWs hW ε hε
  let B := constantIncrementField Q hQ
  obtain ⟨A',hAA',hA',hA's,hA'ell,hA'bound⟩ := hA.exists_affine_symmetric_elliptic_representative
    (constantIncrementField_bounded Q hQ) (constantIncrementField_symmetric Q hQ) hAs hEll hBound
  have hsets : {s ∈ J | ¬ TwoPhasePotentialWindowClearance (affineField A B s) W k₀ k I ε} =
      {s ∈ J | ¬ TwoPhasePotentialWindowClearance (affineField A' B s) W k₀ k I ε} := by
    ext s
    have hadjusted := affineField_congr_ae hAA' (EventuallyEq.rfl (f := B)) s
    simp only [mem_ofPred_eq,twoPhasePotentialWindowClearance_congr_ae hadjusted]
  change volume {s ∈ J | ¬ TwoPhasePotentialWindowClearance (affineField A B s) W k₀ k I ε} ≤
    ENNReal.ofReal (D*ε^γ)
  rw [hsets]
  exact hmeasure A' hA' W hA's hA'ell hA'bound hWs hW ε hε

/-- The same almost-everywhere result for a bounded real multiplication potential. -/
theorem uniform_ae_rationalKernel_nearCollision_on_admissible_compact_with_real_potential
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.PosSemidef) (hQ₀ : Q ≠ 0)
    (hker : HasRationalKernel Q) (k₀ : Phase) (O : Set Phase) (hO : IsOpen O) (hO₀ : O.Nonempty) :
    ∃ k ∈ O, ∀ {a M V₀ t H : ℝ}, 0 < a → 0 ≤ M → 0 ≤ V₀ →
      ∀ (J I : Set ℝ), IsCompact J → J ⊆ Ioi t → I ⊆ Iic H →
        let B := constantIncrementField Q hQ
        ∃ D γ δ : ℝ, 0 < D ∧ 0 < γ ∧ 0 < δ ∧
          ∀ (A : Field) (_hA : BoundedField A) (V : Cell → ℝ) (hV : BoundedPotential V),
            (∀ᵐ x : Cell ∂volume, ∀ i j, A x i j = A x j i) →
            (∀ᵐ x : Cell ∂volume, ∀ v : Phase,
              a * (∑ i, v i ^ 2) ≤ ∑ i, ∑ j, affineField A B t x i j * (v i * v j)) →
            (∀ i j, ∀ᵐ x : Cell ∂volume, |A x i j| ≤ M) → (∀ᵐ x : Cell ∂volume, |V x| ≤ V₀) →
            ∀ ε ∈ Ioo 0 δ,
              volume {s ∈ J | ¬ TwoPhasePotentialWindowClearance (affineField A B s)
                (potentialOperator V hV) k₀ k I ε} ≤ ENNReal.ofReal (D*ε^γ) := by
  obtain ⟨k,hk,hnear⟩ :=
    uniform_ae_rationalKernel_nearCollision_on_admissible_compact_with_bounded_potential Q hQ hQ₀ hker k₀ O hO hO₀
  refine ⟨k,hk,?_⟩
  intro a M V₀ t H ha hM hV₀ J I hJ hJt hI
  obtain ⟨D,γ,δ,hD,hγ,hδ,hmeasure⟩ := hnear ha hM hV₀ J I hJ hJt hI
  exact ⟨D,γ,δ,hD,hγ,hδ,fun A hA V hV hAs hEll hBound hVBound =>
    hmeasure A hA (potentialOperator V hV) hAs hEll hBound (potentialOperator_isSelfAdjoint V hV)
      (potentialOperator_norm_le_of_ae_bound V hV hV₀ hVBound)⟩

/-- Uniform counting and finite-list clearance on signed compact windows
under almost-everywhere symmetry and ellipticity at an earlier scale. -/
theorem uniform_ae_constant_count_and_clearance_on_admissible_compact_of_gap
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.PosSemidef) (k₀ k : Phase)
    (hsep : ∀ K : Set ℝ, IsCompact K → ∃ δ > 0, ∀ E ∈ K,
      eitherSpectralGap (range (constantModeEnergy Q k₀)) (range (constantModeEnergy Q k)) E δ)
    {a M V₀ t H : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hV₀ : 0 ≤ V₀)
    (J I : Set ℝ) (hJ : IsCompact J) (hJt : J ⊆ Ioi t) (hI : I ⊆ Iic H) :
      let B := constantIncrementField Q hQ
      ∃ N : ℕ, (∀ (A : Field) (_hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
        (∀ᵐ x : Cell ∂volume, ∀ i j, A x i j = A x j i) →
        (∀ᵐ x : Cell ∂volume, ∀ v : Phase,
          a * (∑ i, v i ^ 2) ≤ ∑ i, ∑ j, affineField A B t x i j * (v i * v j)) →
        (∀ i j, ∀ᵐ x : Cell ∂volume, |A x i j| ≤ M) → IsSelfAdjoint W → ‖W‖ ≤ V₀ →
        {s ∈ J | ∃ E ∈ I, PresentWithPotential (affineField A B s) W k₀ E ∧
          PresentWithPotential (affineField A B s) W k E}.encard ≤ N) ∧
        ∀ F : Finset ℝ, (↑F : Set ℝ) ⊆ J → N < F.card →
          ∃ r > 0, ∀ (A : Field) (_hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
            (∀ᵐ x : Cell ∂volume, ∀ i j, A x i j = A x j i) →
            (∀ᵐ x : Cell ∂volume, ∀ v : Phase,
              a * (∑ i, v i ^ 2) ≤ ∑ i, ∑ j, affineField A B t x i j * (v i * v j)) →
            (∀ i j, ∀ᵐ x : Cell ∂volume, |A x i j| ≤ M) → IsSelfAdjoint W → ‖W‖ ≤ V₀ →
            ∃ s ∈ F, TwoPhasePotentialWindowClearance (affineField A B s) W k₀ k I r := by
  obtain ⟨N,hcount,hclear⟩ := uniform_constant_count_and_clearance_on_admissible_compact_of_gap Q hQ k₀ k hsep
    ha hM hV₀ J I hJ hJt hI
  let B := constantIncrementField Q hQ
  have hB := constantIncrementField_bounded Q hQ
  have hBs := constantIncrementField_symmetric Q hQ
  refine ⟨N,?_,?_⟩
  · intro A hA W hAs hEll hBound hWs hW
    obtain ⟨A',hAA',hA',hA's,hA'ell,hA'bound⟩ :=
      hA.exists_affine_symmetric_elliptic_representative hB hBs hAs hEll hBound
    refine (encard_le_encard ?_).trans (hcount A' hA' W hA's hA'ell hA'bound hWs hW)
    rintro s ⟨hs,E,hE,h₀,h₁⟩
    have h := affineField_congr_ae hAA' (EventuallyEq.rfl (f := B)) s
    exact ⟨hs,E,hE,(presentWithPotential_congr_ae h W k₀ E).mp h₀,
      (presentWithPotential_congr_ae h W k E).mp h₁⟩
  · intro F hF hN
    obtain ⟨r,hr,hsep⟩ := hclear F hF hN
    refine ⟨r,hr,?_⟩
    intro A hA W hAs hEll hBound hWs hW
    obtain ⟨A',hAA',hA',hA's,hA'ell,hA'bound⟩ :=
      hA.exists_affine_symmetric_elliptic_representative hB hBs hAs hEll hBound
    obtain ⟨s,hs,hs'⟩ := hsep A' hA' W hA's hA'ell hA'bound hWs hW
    have h := affineField_congr_ae hAA' (EventuallyEq.rfl (f := B)) s
    exact ⟨s,hs,(twoPhasePotentialWindowClearance_congr_ae h W k₀ k I r).mpr hs'⟩

/-- A rational-kernel increment supplies a separated phase for the almost-everywhere result. -/
theorem uniform_ae_rationalKernel_count_and_clearance_on_admissible_compact
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.PosSemidef) (hQ₀ : Q ≠ 0)
    (hker : HasRationalKernel Q) (k₀ : Phase) (O : Set Phase) (hO : IsOpen O) (hO₀ : O.Nonempty) :
    ∃ k ∈ O, ∀ {a M V₀ t H : ℝ}, 0 < a → 0 ≤ M → 0 ≤ V₀ →
      ∀ J I : Set ℝ, IsCompact J → J ⊆ Ioi t → I ⊆ Iic H →
      let B := constantIncrementField Q hQ
      ∃ N : ℕ, (∀ (A : Field) (_hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
        (∀ᵐ x : Cell ∂volume, ∀ i j, A x i j = A x j i) →
        (∀ᵐ x : Cell ∂volume, ∀ v : Phase,
          a * (∑ i, v i ^ 2) ≤ ∑ i, ∑ j, affineField A B t x i j * (v i * v j)) →
        (∀ i j, ∀ᵐ x : Cell ∂volume, |A x i j| ≤ M) → IsSelfAdjoint W → ‖W‖ ≤ V₀ →
        {s ∈ J | ∃ E ∈ I, PresentWithPotential (affineField A B s) W k₀ E ∧
          PresentWithPotential (affineField A B s) W k E}.encard ≤ N) ∧
        ∀ F : Finset ℝ, (↑F : Set ℝ) ⊆ J → N < F.card →
          ∃ r > 0, ∀ (A : Field) (_hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
            (∀ᵐ x : Cell ∂volume, ∀ i j, A x i j = A x j i) →
            (∀ᵐ x : Cell ∂volume, ∀ v : Phase,
              a * (∑ i, v i ^ 2) ≤ ∑ i, ∑ j, affineField A B t x i j * (v i * v j)) →
            (∀ i j, ∀ᵐ x : Cell ∂volume, |A x i j| ≤ M) → IsSelfAdjoint W → ‖W‖ ≤ V₀ →
            ∃ s ∈ F, TwoPhasePotentialWindowClearance (affineField A B s) W k₀ k I r := by
  obtain ⟨k,hk,hsep⟩ := rationalKernel_compact_gaps Q hQ hQ₀ hker k₀ O hO hO₀
  exact ⟨k,hk,fun ha hM hV₀ J I hJ hJt hI =>
    uniform_ae_constant_count_and_clearance_on_admissible_compact_of_gap Q hQ k₀ k hsep ha hM hV₀ J I hJ hJt hI⟩

end PeriodicAcoustic
