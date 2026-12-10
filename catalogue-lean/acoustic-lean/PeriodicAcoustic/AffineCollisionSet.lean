import PeriodicAcoustic.CompactWindowStability
import PeriodicAcoustic.GenericAnchor
import PeriodicAcoustic.CollisionCondensation

/-! The actual common-energy set of two weak fibres along an affine
coefficient path, and its link to closed-set continuation. -/

noncomputable section

open Set Filter
open scoped Topology

namespace PeriodicAcoustic

/-- The two fibres share a weak eigenvalue at the given material parameter. -/
def affineCommonEnergies (A B : Field) (I : Set ℝ) (k₀ k₁ : Phase) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ I ∧ Present (affineField A B p.1) k₀ p.2 ∧ Present (affineField A B p.1) k₁ p.2}

theorem continuous_affineField_entry (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (i j : Fin 3) : Continuous (fun s => fieldEntryCLM (affineField A B s) (affineField_bounded A B hA hB s) i j) := by
  simp only [fieldEntryCLM_affine A B hA hB]
  exact continuous_const.add (Complex.continuous_ofReal.smul continuous_const)

theorem affineCommonEnergies_isClosed (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    {I : Set ℝ} (hI : IsClosed I) (hell : ∀ s ∈ I, ∃ a > 0, RealElliptic (affineField A B s) a)
    (k₀ k₁ : Phase) : IsClosed (affineCommonEnergies A B I k₀ k₁) := by
  let F (s : ℝ) := affineField A B s
  let hF (s : ℝ) := affineField_bounded A B hA hB s
  let O (k : Phase) : Set (ℝ × ℝ) := {p | IsUnit (formPencil (F p.1) (hF p.1) p.2 k)}
  have ho (k : Phase) : IsOpen (O k) := (Units.isOpen (R := formGraph 0 →L[ℂ] formGraph 0)).preimage
    (continuous_parametric_formPencil F hF (continuous_affineField_entry A B hA hB) k)
  have he : affineCommonEnergies A B I k₀ k₁ = Prod.fst ⁻¹' I ∩ (O k₀ ∪ O k₁)ᶜ := by
    ext p
    change (p.1 ∈ I ∧ Present (F p.1) k₀ p.2 ∧ Present (F p.1) k₁ p.2) ↔
      p.1 ∈ I ∧ ¬ (IsUnit (formPencil (F p.1) (hF p.1) p.2 k₀) ∨ IsUnit (formPencil (F p.1) (hF p.1) p.2 k₁))
    by_cases h : p.1 ∈ I
    · obtain ⟨a, ha, hf⟩ := hell p.1 h
      rw [isUnit_formPencil_iff_omitted _ _ a ha hf, isUnit_formPencil_iff_omitted _ _ a ha hf]
      simp [h, F]
    · simp only [h, false_and]
  rw [he]
  exact (hI.preimage continuous_fst).inter ((ho k₀).union (ho k₁)).isClosed_compl

theorem affineCommonEnergies_nonneg (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    {I : Set ℝ} (hell : ∀ s ∈ I, ∃ a > 0, RealElliptic (affineField A B s) a)
    (k₀ k₁ : Phase) (p : ℝ × ℝ) (hp : p ∈ affineCommonEnergies A B I k₀ k₁) : 0 ≤ p.2 := by
  obtain ⟨a, ha, hf⟩ := hell p.1 hp.1
  exact present_nonneg ha.le (affineField_bounded A B hA hB p.1) hf hp.2.1

/-- A separated endpoint rules out an uncountable family of common energies
once the retained collisions satisfy the local forward estimate. -/
theorem affineCollisionParameters_countable_of_forward (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (t₀ t₁ C : ℝ) (hell : ∀ s ∈ Icc t₀ t₁, ∃ a > 0, RealElliptic (affineField A B s) a)
    (k₀ k₁ : Phase) (hsep : SeparatedFibres (affineField A B t₁) k₀ k₁)
    (hstep : ForwardCollisionBound (collisionCondensation (affineCommonEnergies A B (Icc t₀ t₁) k₀ k₁)) t₀ t₁ C) :
    {s ∈ Icc t₀ t₁ | ¬ SeparatedFibres (affineField A B s) k₀ k₁}.Countable := by
  let S := affineCommonEnergies A B (Icc t₀ t₁) k₀ k₁
  have hs : IsClosed S := affineCommonEnergies_isClosed A B hA hB isClosed_Icc hell k₀ k₁
  have hp : ∀ p ∈ S, 0 ≤ p.2 := affineCommonEnergies_nonneg A B hA hB hell k₀ k₁
  have h₁ : ∀ e, (t₁,e) ∉ S := fun e he => hsep e he.2
  apply (collisionParameters_countable_of_forward_condensation hs hp t₀ t₁ C hstep h₁).mono
  rintro s ⟨hsI, hn⟩
  have he : ∃ E, Present (affineField A B s) k₀ E ∧ Present (affineField A B s) k₁ E := by
    change ¬ ∀ E, ¬ (Present (affineField A B s) k₀ E ∧ Present (affineField A B s) k₁ E) at hn
    by_contra! h
    exact hn (fun e hp => h e hp.1 hp.2)
  obtain ⟨E, hE⟩ := he
  exact ⟨(s, E), ⟨⟨hsI, hE⟩, hsI⟩, rfl⟩

end PeriodicAcoustic
