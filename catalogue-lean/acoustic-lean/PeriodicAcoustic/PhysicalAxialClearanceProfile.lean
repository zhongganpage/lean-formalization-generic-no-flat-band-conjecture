import PeriodicAcoustic.UniformAxialNearCollisionRebase
import PeriodicAcoustic.UniformClearanceProfile

/-! A uniform clearance profile for a countable list of physical energy
windows, with a prescribed measure budget for the exceptional parameters. -/

noncomputable section

open Set MeasureTheory UnitAddTorus

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- It suffices to know the power-law estimate at arbitrarily small
radii, with an independent positive radius threshold for every window. -/
theorem exists_uniform_clearance_profile_at_small_radii
    {X Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {B : ℝ} (hB : 0 < B)
    (C γ δ : ℕ → ℝ) (hC : ∀ n, 0 < C n) (hγ : ∀ n, 0 < γ n) (hδ : ∀ n, 0 < δ n)
    (bad : X → ℕ → ℝ → Set Ω)
    (hbad : ∀ x n ε, ε ∈ Ioo 0 (δ n) → μ (bad x n ε) ≤ ENNReal.ofReal (C n*ε^γ n)) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n ∧ ε n ≤ 1) ∧
      ∀ x, μ (⋃ n, bad x n (ε n)) ≤ ENNReal.ofReal B := by
  let shrink (n : ℕ) (r : ℝ) := min (δ n/2) r
  have hshrink (n : ℕ) {r : ℝ} (hr : 0 < r) : shrink n r ∈ Ioo 0 (δ n) :=
    ⟨lt_min (half_pos (hδ n)) hr, (min_le_left _ _).trans_lt (half_lt_self (hδ n))⟩
  have hbad' (x : X) (n : ℕ) (r : ℝ) (hr : 0 < r) (_ : r ≤ 1) :
      μ (bad x n (shrink n r)) ≤ ENNReal.ofReal (C n*r^γ n) :=
    (hbad x n _ (hshrink n hr)).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hshrink n hr).1.le (min_le_right _ _) (hγ n).le) (hC n).le))
  obtain ⟨ε,hε,hmeasure⟩ := exists_uniform_clearance_profile μ hB C γ hC hγ
    (fun x n r => bad x n (shrink n r)) hbad'
  exact ⟨fun n => shrink n (ε n),
    fun n => ⟨(hshrink n (hε n).1).1,(min_le_right _ _).trans (hε n).2⟩,hmeasure⟩

/-- A single positive clearance tolerance per window works uniformly
over all bases and bounded self-adjoint potentials outside a set of
adjustments of at most the prescribed measure. -/
theorem uniform_measurable_axial_clearance_profile_with_bounded_potential
    (j : Fin 3) {a M V₀ B : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hV₀ : 0 ≤ V₀) (hB : 0 < B)
    (J : Set ℝ) (hJ : IsCompact J) (hJadm : J ⊆ Ioi (-a))
    (I : ℕ → Set ℝ) (H : ℕ → ℝ) (hI : ∀ n, I n ⊆ Iic (H n)) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n ∧ ε n ≤ 1) ∧
      ∀ (A : Field) (_hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
        (∀ x i l, A x i l = A x l i) → RealElliptic A a →
        (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) → IsSelfAdjoint W → ‖W‖ ≤ V₀ →
        volume (⋃ n, {s ∈ J | ¬ TwoPhasePotentialWindowClearance
          (affineField A (axialStiffnessField j) s) W 0 (axialComparisonPhase j) (I n) (ε n)}) ≤
            ENNReal.ofReal B := by
  choose C γ δ hC hγ hδ hmeasure using fun n =>
    uniform_measurable_axial_nearCollision_volume_on_admissible_compact_with_bounded_potential
      j ha hM hV₀ J (I n) hJ hJadm (hI n)
  let X := {p : Field × (CellL2 →L[ℂ] CellL2) | BoundedField p.1 ∧
    (∀ x i l, p.1 x i l = p.1 x l i) ∧ RealElliptic p.1 a ∧
    (∀ i l, ∀ᵐ x : Cell ∂volume, |p.1 x i l| ≤ M) ∧ IsSelfAdjoint p.2 ∧ ‖p.2‖ ≤ V₀}
  let bad (x : X) (n : ℕ) (ε : ℝ) := {s ∈ J | ¬ TwoPhasePotentialWindowClearance
    (affineField x.1.1 (axialStiffnessField j) s) x.1.2 0 (axialComparisonPhase j) (I n) ε}
  have hb (x : X) (n : ℕ) (ε : ℝ) (hε : ε ∈ Ioo 0 (δ n)) :
      volume (bad x n ε) ≤ ENNReal.ofReal (C n*ε^γ n) := by
    obtain ⟨hA,hAs,hEll,hBound,hWs,hW⟩ := x.property
    exact hmeasure n x.1.1 hA x.1.2 hAs hEll hBound hWs hW ε hε
  obtain ⟨ε,hε,hprofile⟩ := exists_uniform_clearance_profile_at_small_radii volume hB C γ δ hC hγ hδ bad hb
  refine ⟨ε,hε,fun A hA W hAs hEll hBound hWs hW => ?_⟩
  exact hprofile (⟨(A,W),hA,hAs,hEll,hBound,hWs,hW⟩ : X)

/-- The same common clearance profile for pure divergence. -/
theorem uniform_measurable_axial_clearance_profile
    (j : Fin 3) {a M B : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hB : 0 < B)
    (J : Set ℝ) (hJ : IsCompact J) (hJadm : J ⊆ Ioi (-a))
    (I : ℕ → Set ℝ) (H : ℕ → ℝ) (hI : ∀ n, I n ⊆ Iic (H n)) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n ∧ ε n ≤ 1) ∧
      ∀ (A : Field) (_hA : BoundedField A), (∀ x i l, A x i l = A x l i) → RealElliptic A a →
        (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) →
        volume (⋃ n, {s ∈ J | ¬ TwoPhaseWindowClearance
          (affineField A (axialStiffnessField j) s) 0 (axialComparisonPhase j) (I n) (ε n)}) ≤
            ENNReal.ofReal B := by
  obtain ⟨ε,hε,hmeasure⟩ := uniform_measurable_axial_clearance_profile_with_bounded_potential
    j (V₀ := 0) ha hM le_rfl hB J hJ hJadm I H hI
  refine ⟨ε,hε,fun A hA hAs hEll hBound => ?_⟩
  simpa [TwoPhasePotentialWindowClearance,TwoPhaseWindowClearance,PresentWithPotential,Present] using
    hmeasure A hA 0 hAs hEll hBound (by simp) (by simp)

end PeriodicAcoustic
