import PeriodicAcoustic.FieldAERepresentative
import PeriodicAcoustic.UniformMeasurableAxialCounting

/-! Uniform axial collision counts and clearance on the almost-everywhere
conductivity class. The representative may depend on the conductivity;
the counting bound and the clearance radius do not. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

theorem twoPhaseWindowClearance_congr_ae {A B : Field} (hAB : A =ᵐ[volume] B)
    (k l : Phase) (I : Set ℝ) (r : ℝ) :
    TwoPhaseWindowClearance A k l I r ↔ TwoPhaseWindowClearance B k l I r := by
  simp only [TwoPhaseWindowClearance,present_congr_ae hAB]

/-- A positive clearance supplies an omitting phase at each energy. -/
theorem TwoPhaseWindowClearance.noFlatOn {A : Field} {k l : Phase} {I : Set ℝ} {r : ℝ}
    (h : TwoPhaseWindowClearance A k l I r) (hr : 0 < r) : NoFlatOn A I := by
  apply (noFlatOn_iff_not_flat A I).mpr
  intro E hE hflat
  have he : |E-E| < r := by simpa only [sub_self,abs_zero] using hr
  exact (h E hE).elim (fun hk => hk E he (hflat k)) (fun hl => hl E he (hflat l))

/-- The compact-set uniform count and clearance with ellipticity and
symmetry imposed only almost everywhere. -/
theorem uniform_ae_measurable_axial_count_and_clearance_on_compact (j : Fin 3) {a M H : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M) (J I : Set ℝ) (hJ : IsCompact J)
    (hJs : J ⊆ Ioi (-a)) (hI : I ⊆ Iic H) :
    ∃ N : ℕ, (∀ A : Field, BoundedField A →
      (∀ᵐ x : Cell ∂volume, ∀ i l, A x i l = A x l i) →
      (∀ᵐ x : Cell ∂volume, ∀ v : Phase,
        a * (∑ i, v i ^ 2) ≤ ∑ i, ∑ l, A x i l * (v i * v l)) →
      (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) →
      {s ∈ J | ∃ E ∈ I, Present (affineField A (axialStiffnessField j) s) 0 E ∧
        Present (affineField A (axialStiffnessField j) s) (axialComparisonPhase j) E}.encard ≤ N) ∧
      ∀ F : Finset ℝ, (↑F : Set ℝ) ⊆ J → N < F.card →
        ∃ r > 0, ∀ A : Field, BoundedField A →
          (∀ᵐ x : Cell ∂volume, ∀ i l, A x i l = A x l i) →
          (∀ᵐ x : Cell ∂volume, ∀ v : Phase,
            a * (∑ i, v i ^ 2) ≤ ∑ i, ∑ l, A x i l * (v i * v l)) →
          (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) →
          ∃ s ∈ F, TwoPhaseWindowClearance (affineField A (axialStiffnessField j) s)
            0 (axialComparisonPhase j) I r := by
  obtain ⟨N,hCount,hClear⟩ := uniform_measurable_axial_count_and_clearance_on_admissible_compact
    j ha hM J I hJ hJs hI
  refine ⟨N,?_,?_⟩
  · intro A hA hsym hell hbound
    obtain ⟨B,hAB,hB,hBsym,hBell,hBbound⟩ := hA.exists_symmetric_elliptic_representative hsym hell hbound
    refine (encard_le_encard ?_).trans (hCount B hB hBsym hBell
      (fun i l => Eventually.of_forall fun x => hBbound x i l))
    rintro s ⟨hs,E,hE,h₀,h₁⟩
    have hab := affineField_congr_ae hAB (EventuallyEq.rfl (f := axialStiffnessField j)) s
    exact ⟨hs,E,hE,(present_congr_ae hab 0 E).mp h₀,
      (present_congr_ae hab (axialComparisonPhase j) E).mp h₁⟩
  · intro F hF hcard
    obtain ⟨r,hr,hradius⟩ := hClear F hF hcard
    refine ⟨r,hr,fun A hA hsym hell hbound => ?_⟩
    obtain ⟨B,hAB,hB,hBsym,hBell,hBbound⟩ := hA.exists_symmetric_elliptic_representative hsym hell hbound
    obtain ⟨s,hs,hclear⟩ := hradius B hB hBsym hBell
      (fun i l => Eventually.of_forall fun x => hBbound x i l)
    have hab := affineField_congr_ae hAB (EventuallyEq.rfl (f := axialStiffnessField j)) s
    exact ⟨s,hs,(twoPhaseWindowClearance_congr_ae hab 0 (axialComparisonPhase j) I r).mpr hclear⟩

end PeriodicAcoustic
