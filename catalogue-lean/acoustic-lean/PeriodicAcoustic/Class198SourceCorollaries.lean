import PeriodicAcoustic.AERationalKernelClearanceProfile
import PeriodicAcoustic.AxialClearanceHighTail

/-! Source corollaries for the bounded-window adjustment theorem. -/

noncomputable section

open Set Filter MeasureTheory Matrix UnitAddTorus

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- The common tolerance in each source window `[-n,n]` leaves at least
the specified fraction of the interval for every measurable input. -/
theorem uniform_ae_axial_clearance_profile_fraction_every_energy_with_real_potential
    (j : Fin 3) {a M V0 l r δ : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hV0 : 0 ≤ V0)
    (hlr : l < r) (hδ : 0 < δ) (hJ : Icc l r ⊆ Ioi (-a)) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n ∧ ε n ≤ 1) ∧
      ∀ (A : Field) (_hA : BoundedField A) (V : Cell → ℝ) (hV : BoundedPotential V),
        (∀ᵐ x : Cell ∂volume, ∀ i i', A x i i' = A x i' i) →
        (∀ᵐ x : Cell ∂volume, ∀ v : Phase,
          a * (∑ i, v i ^ 2) ≤ ∑ i, ∑ i', A x i i' * (v i * v i')) →
        (∀ i i', ∀ᵐ x : Cell ∂volume, |A x i i'| ≤ M) →
        (∀ᵐ x : Cell ∂volume, |V x| ≤ V0) →
        ENNReal.ofReal ((1-δ)*(r-l)) ≤ volume {s ∈ Icc l r | ∀ n : ℕ,
          TwoPhasePotentialWindowClearance (affineField A (axialStiffnessField j) s)
            (potentialOperator V hV) 0 (axialComparisonPhase j) (Icc (-(n : ℝ)) (n : ℝ)) (ε n)} := by
  let I (n : ℕ) := Icc (-(n : ℝ)) (n : ℝ)
  have hlen : 0 < r-l := sub_pos.mpr hlr
  obtain ⟨ε, hε, hmeasure⟩ := uniform_ae_measurable_axial_clearance_profile_with_real_potential
    j ha hM hV0 (mul_pos hδ hlen) (Icc l r) isCompact_Icc hJ I (fun n => n)
    (fun _ _ h => h.2)
  refine ⟨ε, hε, fun A hA V hV hAs hEll hBound hVBound => ?_⟩
  let good (s : ℝ) (n : ℕ) := TwoPhasePotentialWindowClearance
    (affineField A (axialStiffnessField j) s) (potentialOperator V hV)
    0 (axialComparisonPhase j) (I n) (ε n)
  have heq : Icc l r \ (⋃ n, {s ∈ Icc l r | ¬ good s n}) = {s ∈ Icc l r | ∀ n, good s n} := by
    ext s
    simp only [Set.mem_sdiff, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hI, hbad⟩
      exact ⟨hI, fun n => Classical.byContradiction fun h => hbad ⟨n, hI, h⟩⟩
    · rintro ⟨hI, hall⟩
      exact ⟨hI, fun ⟨n, _, h⟩ => h (hall n)⟩
  have h := measure_good_clearance_of_bad_budget volume hlen.le hδ.le Real.volume_Icc
    (hmeasure A hA V hV hAs hEll hBound hVBound)
  rw [heq] at h
  exact h

/-- The common high-energy cutoff makes a uniform finite axial adjustment
list work at all energies for measurable coefficients and real potentials. -/
theorem uniform_ae_axial_finitePanel_allEnergy_of_highTail_with_real_potential
    (j : Fin 3) {a M V0 H : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hV0 : 0 ≤ V0)
    (J : Set ℝ) (hJ : IsCompact J) (hJadm : J ⊆ Ioi (-a)) :
    ∃ N : ℕ, ∀ F : Finset ℝ, (↑F : Set ℝ) ⊆ J → N < F.card →
      ∃ r > 0, ∀ (A : Field) (_hA : BoundedField A) (V : Cell → ℝ) (hV : BoundedPotential V),
        (∀ᵐ x : Cell ∂volume, ∀ i l, A x i l = A x l i) →
        (∀ᵐ x : Cell ∂volume, ∀ v : Phase,
          a * (∑ i, v i ^ 2) ≤ ∑ i, ∑ l, A x i l * (v i * v l)) →
        (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) →
        (∀ᵐ x : Cell ∂volume, |V x| ≤ V0) →
        (∀ s ∈ J, ∀ E > H, ∃ q : Phase, ¬ PresentWithPotential
          (affineField A (axialStiffnessField j) s) (potentialOperator V hV) q E) →
        ∃ s ∈ F, TwoPhasePotentialWindowClearance (affineField A (axialStiffnessField j) s)
          (potentialOperator V hV) 0 (axialComparisonPhase j) (Iic H) r ∧
          ∀ E, ∃ q : Phase, ¬ PresentWithPotential
            (affineField A (axialStiffnessField j) s) (potentialOperator V hV) q E := by
  obtain ⟨N, _, hpanel⟩ :=
    uniform_ae_measurable_axial_real_potential_count_and_clearance_on_admissible_compact
      j ha hM hV0 J (Iic H) hJ hJadm Subset.rfl
  refine ⟨N, fun F hF hcard => ?_⟩
  obtain ⟨r, hr, hclear⟩ := hpanel F hF hcard
  refine ⟨r, hr, fun A hA V hV hAs hEll hBound hVBound hhigh => ?_⟩
  obtain ⟨s, hs, hsep⟩ := hclear A hA V hV hAs hEll hBound hVBound
  exact ⟨s, hs, hsep, potential_allEnergy_omission_of_highTail_and_clearance
    hr hsep (hhigh s (hF hs))⟩

/-- The finite-list conclusion for a fixed rational-kernel increment and a
measurable base and potential, including negative admissible adjustments. -/
theorem uniform_ae_rationalKernel_finitePanel_allEnergy_of_highTail_with_real_potential
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.PosSemidef) (hQ0 : Q ≠ 0)
    (hker : HasRationalKernel Q) (k0 : Phase) (O : Set Phase) (hO : IsOpen O) (hO0 : O.Nonempty) :
    ∃ k ∈ O, ∀ {a M V0 t H : ℝ}, 0 < a → 0 ≤ M → 0 ≤ V0 →
      ∀ (J : Set ℝ), IsCompact J → J ⊆ Ioi t →
        let P := constantIncrementField Q hQ
        ∃ N : ℕ, ∀ F : Finset ℝ, (↑F : Set ℝ) ⊆ J → N < F.card →
          ∃ r > 0, ∀ (A : Field) (_hA : BoundedField A) (V : Cell → ℝ) (hV : BoundedPotential V),
            (∀ᵐ x : Cell ∂volume, ∀ i l, A x i l = A x l i) →
            (∀ᵐ x : Cell ∂volume, ∀ v : Phase,
              a * (∑ i, v i ^ 2) ≤ ∑ i, ∑ l, affineField A P t x i l * (v i * v l)) →
            (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) →
            (∀ᵐ x : Cell ∂volume, |V x| ≤ V0) →
            (∀ s ∈ J, ∀ E > H, ∃ q : Phase, ¬ PresentWithPotential
              (affineField A P s) (potentialOperator V hV) q E) →
            ∃ s ∈ F, TwoPhasePotentialWindowClearance (affineField A P s)
              (potentialOperator V hV) k0 k (Iic H) r ∧
              ∀ E, ∃ q : Phase, ¬ PresentWithPotential
                (affineField A P s) (potentialOperator V hV) q E := by
  obtain ⟨k, hk, hpanel⟩ := uniform_ae_rationalKernel_count_and_clearance_on_admissible_compact
    Q hQ hQ0 hker k0 O hO hO0
  refine ⟨k, hk, ?_⟩
  intro a M V0 t H ha hM hV0 J hJ hJt
  obtain ⟨N, _, hclear⟩ := hpanel ha hM hV0 J (Iic H) hJ hJt Subset.rfl
  refine ⟨N, fun F hF hcard => ?_⟩
  obtain ⟨r, hr, hsep⟩ := hclear F hF hcard
  refine ⟨r, hr, fun A hA V hV hAs hEll hBound hVBound hhigh => ?_⟩
  obtain ⟨s, hs, hsClear⟩ := hsep A hA (potentialOperator V hV) hAs hEll hBound
    (potentialOperator_isSelfAdjoint V hV) (potentialOperator_norm_le_of_ae_bound V hV hV0 hVBound)
  exact ⟨s, hs, hsClear, potential_allEnergy_omission_of_highTail_and_clearance
    hr hsClear (hhigh s (hF hs))⟩

/-- The projection onto the two marked horizontal coordinates. -/
def class198HorizontalProjection : Matrix (Fin 3) (Fin 3) ℝ :=
  diagonal (![1, 1, 0] : Fin 3 → ℝ)

private theorem class198_horizontal_modeEnergy (k : Phase) (n : Index) :
    constantModeEnergy class198HorizontalProjection k n = (momentum k n 0)^2 + (momentum k n 1)^2 := by
  simp [constantModeEnergy, class198HorizontalProjection, Fin.sum_univ_three, pow_two]

/-- At phase zero the horizontal projection's free levels in units of `π²`
are integer multiples of `4`. -/
theorem class198_horizontal_freeLevel_zero_mod_four (n : Index) :
    constantModeEnergy class198HorizontalProjection 0 n =
      Real.pi^2 * ((4 * ((n 0)^2 + (n 1)^2) : ℤ) : ℝ) := by
  rw [class198_horizontal_modeEnergy]
  push_cast
  simp [momentum]
  ring

/-- The horizontal half-shift changes the residue of every free level
from `0` to `1` modulo `4`, in the same energy units. -/
theorem class198_horizontal_freeLevel_shift_mod_four (n : Index) :
    constantModeEnergy class198HorizontalProjection (axialComparisonPhase 0) n =
      Real.pi^2 * ((4 * ((n 0)^2 + n 0 + (n 1)^2) + 1 : ℤ) : ℝ) := by
  rw [class198_horizontal_modeEnergy]
  push_cast
  simp [momentum, axialComparisonPhase]
  ring

theorem class198_horizontal_phase_freeLevels_disjoint :
    Disjoint (range (constantModeEnergy class198HorizontalProjection 0))
      (range (constantModeEnergy class198HorizontalProjection (axialComparisonPhase 0))) := by
  rw [disjoint_left]
  rintro _ ⟨n, rfl⟩ ⟨m, h⟩
  rw [class198_horizontal_freeLevel_shift_mod_four, class198_horizontal_freeLevel_zero_mod_four] at h
  have hpi : Real.pi^2 ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
  have hcast := mul_left_cancel₀ hpi h
  have hint : 4 * ((m 0)^2 + m 0 + (m 1)^2) + 1 = 4 * ((n 0)^2 + (n 1)^2) := by
    exact_mod_cast hcast
  omega

/-- The same two phases give a uniform alternate gap of at least `π²/2`
at every energy, including above all compact windows. -/
theorem class198_horizontal_phase_uniform_gap (E : ℝ) :
    eitherSpectralGap (range (constantModeEnergy class198HorizontalProjection 0))
      (range (constantModeEnergy class198HorizontalProjection (axialComparisonPhase 0)))
      E (Real.pi^2 / 2) := by
  have hLevels (n m : Index) : Real.pi^2 ≤
      |constantModeEnergy class198HorizontalProjection (axialComparisonPhase 0) m -
        constantModeEnergy class198HorizontalProjection 0 n| := by
    rw [class198_horizontal_freeLevel_shift_mod_four, class198_horizontal_freeLevel_zero_mod_four,
      ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _), ← Int.cast_sub]
    have hInt : 1 ≤ |4 * ((m 0)^2 + m 0 + (m 1)^2) + 1 - 4 * ((n 0)^2 + (n 1)^2)| := by
      have hne : 4 * ((m 0)^2 + m 0 + (m 1)^2) + 1 - 4 * ((n 0)^2 + (n 1)^2) ≠ 0 := by omega
      have hp := abs_pos.mpr hne
      omega
    have hReal : (1 : ℝ) ≤ ((|4 * ((m 0)^2 + m 0 + (m 1)^2) + 1 - 4 * ((n 0)^2 + (n 1)^2)| : ℤ) : ℝ) := by
      exact_mod_cast hInt
    simpa only [Int.cast_abs, mul_one] using mul_le_mul_of_nonneg_left hReal (sq_nonneg Real.pi)
  unfold eitherSpectralGap
  by_cases h : ∀ x ∈ range (constantModeEnergy class198HorizontalProjection 0), Real.pi^2 / 2 ≤ |x - E|
  · exact Or.inl h
  · push Not at h
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := h
    refine Or.inr ?_
    rintro _ ⟨m, rfl⟩
    have htriangle := abs_sub_le
      (constantModeEnergy class198HorizontalProjection (axialComparisonPhase 0) m) E
      (constantModeEnergy class198HorizontalProjection 0 n)
    rw [abs_sub_comm E] at htriangle
    linarith only [hLevels n m, htriangle, hn]

end PeriodicAcoustic
