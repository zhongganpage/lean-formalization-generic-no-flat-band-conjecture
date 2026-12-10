import PeriodicAcoustic.UniformRationalKernelNearCollision
import PeriodicAcoustic.PhysicalAxialClearanceProfile
import PeriodicAcoustic.AxialClearanceHighTail

/-! Countable clearance profiles and a high-energy splice for constant
positive semidefinite increments with rational kernel. -/

noncomputable section

open Set MeasureTheory UnitAddTorus Matrix

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- Choose the comparison phase first. On any admissible compact scale set,
one common sequence of tolerances works for all coefficient and potential
data outside a set of adjustments of at most the prescribed measure. -/
theorem uniform_rationalKernel_clearance_profile_with_bounded_potential
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.PosSemidef) (hQ₀ : Q ≠ 0)
    (hker : HasRationalKernel Q) (k₀ : Phase) (O : Set Phase) (hO : IsOpen O) (hO₀ : O.Nonempty) :
    ∃ k ∈ O, ∀ {a M V₀ t budget : ℝ}, 0 < a → 0 ≤ M → 0 ≤ V₀ → 0 < budget →
      ∀ (J : Set ℝ), IsCompact J → J ⊆ Ioi t →
      ∀ (I : ℕ → Set ℝ) (H : ℕ → ℝ), (∀ n, I n ⊆ Iic (H n)) →
        let P := constantIncrementField Q hQ
        ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n ∧ ε n ≤ 1) ∧
          ∀ (A : Field) (_hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
            (∀ x i j, A x i j = A x j i) → RealElliptic (affineField A P t) a →
            (∀ i j, ∀ᵐ x : Cell ∂volume, |A x i j| ≤ M) → IsSelfAdjoint W → ‖W‖ ≤ V₀ →
            volume (⋃ n, {s ∈ J | ¬ TwoPhasePotentialWindowClearance
              (affineField A P s) W k₀ k (I n) (ε n)}) ≤ ENNReal.ofReal budget := by
  obtain ⟨k,hk,hnear⟩ :=
    uniform_rationalKernel_nearCollision_on_admissible_compact_with_bounded_potential Q hQ hQ₀ hker k₀ O hO hO₀
  refine ⟨k,hk,?_⟩
  intro a M V₀ t budget ha hM hV₀ hbudget J hJ hJt I H hI
  let P := constantIncrementField Q hQ
  choose C γ δ hC hγ hδ hmeasure using fun n => hnear ha hM hV₀ J (I n) hJ hJt (hI n)
  let X := {p : Field × (CellL2 →L[ℂ] CellL2) | BoundedField p.1 ∧
    (∀ x i j, p.1 x i j = p.1 x j i) ∧ RealElliptic (affineField p.1 P t) a ∧
    (∀ i j, ∀ᵐ x : Cell ∂volume, |p.1 x i j| ≤ M) ∧ IsSelfAdjoint p.2 ∧ ‖p.2‖ ≤ V₀}
  let bad (x : X) (n : ℕ) (ε : ℝ) := {s ∈ J | ¬ TwoPhasePotentialWindowClearance
    (affineField x.1.1 P s) x.1.2 k₀ k (I n) ε}
  have hb (x : X) (n : ℕ) (ε : ℝ) (hε : ε ∈ Ioo 0 (δ n)) :
      volume (bad x n ε) ≤ ENNReal.ofReal (C n*ε^γ n) := by
    obtain ⟨hA,hAs,hEll,hBound,hWs,hW⟩ := x.property
    exact hmeasure n x.1.1 hA x.1.2 hAs hEll hBound hWs hW ε hε
  obtain ⟨ε,hε,hprofile⟩ := exists_uniform_clearance_profile_at_small_radii volume hbudget C γ δ hC hγ hδ bad hb
  exact ⟨ε,hε,fun A hA W hAs hEll hBound hWs hW => hprofile (⟨(A,W),hA,hAs,hEll,hBound,hWs,hW⟩ : X)⟩

/-- The same profile for periodic real multiplication potentials with a
common essential bound. -/
theorem uniform_rationalKernel_clearance_profile_with_real_potential
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.PosSemidef) (hQ₀ : Q ≠ 0)
    (hker : HasRationalKernel Q) (k₀ : Phase) (O : Set Phase) (hO : IsOpen O) (hO₀ : O.Nonempty) :
    ∃ k ∈ O, ∀ {a M V₀ t budget : ℝ}, 0 < a → 0 ≤ M → 0 ≤ V₀ → 0 < budget →
      ∀ (J : Set ℝ), IsCompact J → J ⊆ Ioi t →
      ∀ (I : ℕ → Set ℝ) (H : ℕ → ℝ), (∀ n, I n ⊆ Iic (H n)) →
        let P := constantIncrementField Q hQ
        ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n ∧ ε n ≤ 1) ∧
          ∀ (A : Field) (_hA : BoundedField A) (V : Cell → ℝ) (hV : BoundedPotential V),
            (∀ x i j, A x i j = A x j i) → RealElliptic (affineField A P t) a →
            (∀ i j, ∀ᵐ x : Cell ∂volume, |A x i j| ≤ M) → (∀ᵐ x : Cell ∂volume, |V x| ≤ V₀) →
            volume (⋃ n, {s ∈ J | ¬ TwoPhasePotentialWindowClearance
              (affineField A P s) (potentialOperator V hV) k₀ k (I n) (ε n)}) ≤ ENNReal.ofReal budget := by
  obtain ⟨k,hk,hprofile⟩ :=
    uniform_rationalKernel_clearance_profile_with_bounded_potential Q hQ hQ₀ hker k₀ O hO hO₀
  refine ⟨k,hk,?_⟩
  intro a M V₀ t budget ha hM hV₀ hbudget J hJ hJt I H hI
  obtain ⟨ε,hε,hmeasure⟩ := hprofile ha hM hV₀ hbudget J hJ hJt I H hI
  exact ⟨ε,hε,fun A hA V hV hAs hEll hBound hVb =>
    hmeasure A hA (potentialOperator V hV) hAs hEll hBound (potentialOperator_isSelfAdjoint V hV)
      (potentialOperator_norm_le_of_ae_bound V hV hV₀ hVb)⟩

/-- On a positive-length compact interval, the simultaneous good set
has measure at least the stated fraction of the interval's length. -/
theorem uniform_rationalKernel_clearance_profile_fraction_with_real_potential
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.PosSemidef) (hQ₀ : Q ≠ 0)
    (hker : HasRationalKernel Q) (k₀ : Phase) (O : Set Phase) (hO : IsOpen O) (hO₀ : O.Nonempty) :
    ∃ k ∈ O, ∀ {a M V₀ t l r δ : ℝ}, 0 < a → 0 ≤ M → 0 ≤ V₀ → t < l → l < r → 0 < δ →
      ∀ (I : ℕ → Set ℝ) (H : ℕ → ℝ), (∀ n, I n ⊆ Iic (H n)) →
        let P := constantIncrementField Q hQ
        ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n ∧ ε n ≤ 1) ∧
          ∀ (A : Field) (_hA : BoundedField A) (V : Cell → ℝ) (hV : BoundedPotential V),
            (∀ x i j, A x i j = A x j i) → RealElliptic (affineField A P t) a →
            (∀ i j, ∀ᵐ x : Cell ∂volume, |A x i j| ≤ M) → (∀ᵐ x : Cell ∂volume, |V x| ≤ V₀) →
            ENNReal.ofReal ((1-δ)*(r-l)) ≤ volume {s ∈ Icc l r | ∀ n,
              TwoPhasePotentialWindowClearance (affineField A P s) (potentialOperator V hV) k₀ k (I n) (ε n)} := by
  obtain ⟨k,hk,hprofile⟩ :=
    uniform_rationalKernel_clearance_profile_with_real_potential Q hQ hQ₀ hker k₀ O hO hO₀
  refine ⟨k,hk,?_⟩
  intro a M V₀ t l r δ ha hM hV₀ htl hlr hδ I H hI
  have hlen : 0 < r-l := sub_pos.mpr hlr
  have hJt : Icc l r ⊆ Ioi t := fun _ hs => htl.trans_le hs.1
  obtain ⟨ε,hε,hmeasure⟩ := hprofile ha hM hV₀ (mul_pos hδ hlen) (Icc l r) isCompact_Icc hJt I H hI
  refine ⟨ε,hε,fun A hA V hV hAs hEll hBound hVb => ?_⟩
  let good (s : ℝ) (n : ℕ) := TwoPhasePotentialWindowClearance (affineField A (constantIncrementField Q hQ) s)
    (potentialOperator V hV) k₀ k (I n) (ε n)
  have heq : Icc l r \ (⋃ n, {s ∈ Icc l r | ¬ good s n}) = {s ∈ Icc l r | ∀ n, good s n} := by
    ext s
    simp only [mem_sdiff,mem_iUnion,mem_ofPred_eq]
    constructor
    · rintro ⟨hs,hbad⟩
      exact ⟨hs,fun n => by
        by_contra h
        exact hbad ⟨n,hs,h⟩⟩
    · rintro ⟨hs,hgood⟩
      exact ⟨hs,fun ⟨n,_,hbad⟩ => hbad (hgood n)⟩
  have hgood := measure_good_clearance_of_bad_budget volume hlen.le hδ.le Real.volume_Icc
    (hmeasure A hA V hV hAs hEll hBound hVb)
  rw [heq] at hgood
  exact hgood

/-- If a common high-energy exclusion is available, a sufficiently long
finite list contains an adjustment with an omitting phase at every energy. -/
theorem uniform_rationalKernel_finitePanel_allEnergy_of_highTail_with_bounded_potential
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.PosSemidef) (hQ₀ : Q ≠ 0)
    (hker : HasRationalKernel Q) (k₀ : Phase) (O : Set Phase) (hO : IsOpen O) (hO₀ : O.Nonempty) :
    ∃ k ∈ O, ∀ {a M V₀ t H : ℝ}, 0 < a → 0 ≤ M → 0 ≤ V₀ →
      ∀ (J : Set ℝ), IsCompact J → J ⊆ Ioi t →
        let P := constantIncrementField Q hQ
        ∃ N : ℕ, ∀ F : Finset ℝ, (↑F : Set ℝ) ⊆ J → N < F.card →
          ∃ r > 0, ∀ (A : Field) (_hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
            (∀ x i j, A x i j = A x j i) → RealElliptic (affineField A P t) a →
            (∀ i j, ∀ᵐ x : Cell ∂volume, |A x i j| ≤ M) → IsSelfAdjoint W → ‖W‖ ≤ V₀ →
            (∀ s ∈ J, ∀ E > H, ∃ q : Phase, ¬ PresentWithPotential (affineField A P s) W q E) →
            ∃ s ∈ F, TwoPhasePotentialWindowClearance (affineField A P s) W k₀ k (Iic H) r ∧
              ∀ E, ∃ q : Phase, ¬ PresentWithPotential (affineField A P s) W q E := by
  obtain ⟨k,hk,hpanel⟩ :=
    uniform_rationalKernel_count_and_clearance_on_admissible_compact Q hQ hQ₀ hker k₀ O hO hO₀
  refine ⟨k,hk,?_⟩
  intro a M V₀ t H ha hM hV₀ J hJ hJt
  obtain ⟨N,_,hclear⟩ := hpanel ha hM hV₀ J (Iic H) hJ hJt Subset.rfl
  refine ⟨N,fun F hF hcard => ?_⟩
  obtain ⟨r,hr,hradius⟩ := hclear F hF hcard
  refine ⟨r,hr,fun A hA W hAs hEll hBound hWs hW hhigh => ?_⟩
  obtain ⟨s,hs,hgood⟩ := hradius A hA W hAs hEll hBound hWs hW
  exact ⟨s,hs,hgood,potential_allEnergy_omission_of_highTail_and_clearance hr hgood (hhigh s (hF hs))⟩

end PeriodicAcoustic
