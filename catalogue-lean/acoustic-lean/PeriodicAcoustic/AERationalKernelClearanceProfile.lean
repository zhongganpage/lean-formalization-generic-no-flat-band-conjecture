import PeriodicAcoustic.AERationalKernelNearCollision
import PeriodicAcoustic.RationalKernelPotentialClearanceProfile
import PeriodicAcoustic.ClearancePowerExtension

/-! Almost-everywhere symmetry and ellipticity suffice for the uniform
clearance profile for counting windows at a fixed rational-kernel increment. -/

open Set Filter MeasureTheory Matrix
open scoped BigOperators

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- One tolerance per window works over the whole coefficient family. On
each positive-length compact adjustment interval, the simultaneous good
set has measure at least the prescribed fraction of the interval length. -/
theorem uniform_ae_rationalKernel_clearance_profile_fraction_with_real_potential
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.PosSemidef) (hQ₀ : Q ≠ 0)
    (hker : HasRationalKernel Q) (k₀ : Phase) (O : Set Phase) (hO : IsOpen O) (hO₀ : O.Nonempty) :
    ∃ k ∈ O, ∀ {a M V₀ t l r δ : ℝ}, 0 < a → 0 ≤ M → 0 ≤ V₀ → t < l → l < r → 0 < δ →
      ∀ (I : ℕ → Set ℝ) (H : ℕ → ℝ), (∀ n, I n ⊆ Iic (H n)) →
        let P := constantIncrementField Q hQ
        ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n ∧ ε n ≤ 1) ∧
          ∀ (A : Field) (_hA : BoundedField A) (V : Cell → ℝ) (hV : BoundedPotential V),
            (∀ᵐ x : Cell ∂volume, ∀ i j, A x i j = A x j i) →
            (∀ᵐ x : Cell ∂volume, ∀ v : Phase,
              a * (∑ i, v i ^ 2) ≤ ∑ i, ∑ j, affineField A P t x i j * (v i*v j)) →
            (∀ i j, ∀ᵐ x : Cell ∂volume, |A x i j| ≤ M) → (∀ᵐ x : Cell ∂volume, |V x| ≤ V₀) →
            ENNReal.ofReal ((1-δ)*(r-l)) ≤ volume {s ∈ Icc l r | ∀ n,
              TwoPhasePotentialWindowClearance (affineField A P s) (potentialOperator V hV) k₀ k (I n) (ε n)} := by
  obtain ⟨k,hk,hprofile⟩ :=
    uniform_rationalKernel_clearance_profile_fraction_with_real_potential Q hQ hQ₀ hker k₀ O hO hO₀
  refine ⟨k,hk,?_⟩
  intro a M V₀ t l r δ ha hM hV₀ htl hlr hδ I H hI
  obtain ⟨ε,hε,hmeasure⟩ := hprofile (t := t) ha hM hV₀ htl hlr hδ I H hI
  refine ⟨ε,hε,fun A hA V hV hAs hEll hBound hVb => ?_⟩
  let P := constantIncrementField Q hQ
  obtain ⟨A',hAA',hA',hA's,hA'ell,hA'bound⟩ := hA.exists_affine_symmetric_elliptic_representative
    (constantIncrementField_bounded Q hQ) (constantIncrementField_symmetric Q hQ) hAs hEll hBound
  have hsets : {s ∈ Icc l r | ∀ n, TwoPhasePotentialWindowClearance (affineField A P s)
      (potentialOperator V hV) k₀ k (I n) (ε n)} =
      {s ∈ Icc l r | ∀ n, TwoPhasePotentialWindowClearance (affineField A' P s)
        (potentialOperator V hV) k₀ k (I n) (ε n)} := by
    ext s
    have hs := affineField_congr_ae hAA' (EventuallyEq.rfl (f := P)) s
    simp only [mem_ofPred_eq,twoPhasePotentialWindowClearance_congr_ae hs]
  change _ ≤ volume {s ∈ Icc l r | ∀ n, TwoPhasePotentialWindowClearance (affineField A P s)
    (potentialOperator V hV) k₀ k (I n) (ε n)}
  rw [hsets]
  exact hmeasure A' hA' V hV hA's hA'ell hA'bound hVb

/-- The compact power law for an essentially bounded real potential
holds at every positive tolerance after enlarging its constant. -/
theorem uniform_ae_rationalKernel_nearCollision_all_radii_with_real_potential
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.PosSemidef) (hQ₀ : Q ≠ 0)
    (hker : HasRationalKernel Q) (k₀ : Phase) (O : Set Phase) (hO : IsOpen O) (hO₀ : O.Nonempty) :
    ∃ k ∈ O, ∀ {a M V₀ t H : ℝ}, 0 < a → 0 ≤ M → 0 ≤ V₀ →
      ∀ (J I : Set ℝ), IsCompact J → J ⊆ Ioi t → I ⊆ Iic H →
        let P := constantIncrementField Q hQ
        ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
          ∀ (A : Field) (_hA : BoundedField A) (V : Cell → ℝ) (hV : BoundedPotential V),
            (∀ᵐ x : Cell ∂volume, ∀ i j, A x i j = A x j i) →
            (∀ᵐ x : Cell ∂volume, ∀ v : Phase,
              a * (∑ i, v i ^ 2) ≤ ∑ i, ∑ j, affineField A P t x i j * (v i*v j)) →
            (∀ i j, ∀ᵐ x : Cell ∂volume, |A x i j| ≤ M) → (∀ᵐ x : Cell ∂volume, |V x| ≤ V₀) →
            ∀ ε > 0, volume {s ∈ J | ¬ TwoPhasePotentialWindowClearance (affineField A P s)
              (potentialOperator V hV) k₀ k I ε} ≤ ENNReal.ofReal (C*ε^γ) := by
  obtain ⟨k,hk,hnear⟩ := uniform_ae_rationalKernel_nearCollision_on_admissible_compact_with_real_potential
    Q hQ hQ₀ hker k₀ O hO hO₀
  refine ⟨k,hk,?_⟩
  intro a M V₀ t H ha hM hV₀ J I hJ hJt hI
  obtain ⟨C,γ,δ,hC,hγ,hδ,hmeasure⟩ := hnear ha hM hV₀ J I hJ hJt hI
  let P := constantIncrementField Q hQ
  let X := {p : Field × (Cell → ℝ) // BoundedField p.1 ∧ BoundedPotential p.2 ∧
    (∀ᵐ x : Cell ∂volume, ∀ i j, p.1 x i j = p.1 x j i) ∧
    (∀ᵐ x : Cell ∂volume, ∀ v : Phase,
      a * (∑ i, v i ^ 2) ≤ ∑ i, ∑ j, affineField p.1 P t x i j * (v i*v j)) ∧
    (∀ i j, ∀ᵐ x : Cell ∂volume, |p.1 x i j| ≤ M) ∧ (∀ᵐ x : Cell ∂volume, |p.2 x| ≤ V₀)}
  let bad (p : X) (ε : ℝ) := {s ∈ J | ¬ TwoPhasePotentialWindowClearance (affineField p.1.1 P s)
    (potentialOperator p.1.2 p.2.2.1) k₀ k I ε}
  have hsmall (p : X) (ε : ℝ) (hε : 0 < ε) (hεδ : ε < δ) :
      volume (bad p ε) ≤ ENNReal.ofReal (C*ε^γ) := by
    obtain ⟨⟨A,V⟩,hA,hV,hAs,hEll,hBound,hVb⟩ := p
    exact hmeasure A hA V hV hAs hEll hBound hVb ε ⟨hε,hεδ⟩
  obtain ⟨D,hD,hall⟩ := exists_uniform_measure_power_of_small_radii volume J hJ.measure_ne_top bad
    (fun _ _ _ hs => hs.1) hC hγ hδ hsmall
  refine ⟨D,γ,hD,hγ,fun A hA V hV hAs hEll hBound hVb ε hε => ?_⟩
  exact hall (⟨(A,V),hA,hV,hAs,hEll,hBound,hVb⟩ : X) ε hε

end PeriodicAcoustic
