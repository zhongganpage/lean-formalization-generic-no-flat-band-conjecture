import PeriodicAcoustic.Class59FiniteAxialReduction
import PeriodicAcoustic.Class59SignedDensity

/-! Every finite axial support extends to a finite reflected support
containing all retained rows. The positive exterior sum is unchanged
on the same physical graph vector. -/

noncomputable section

open Set UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class59

open Class37

theorem exists_finiteReflectedAxialRows_superset (J : Finset ℤ) :
    ∃ S : Finset ℤ, (∀ n ∈ S, 1 ≤ n) ∧ retainedPositiveLabels ⊆ S ∧
      J ⊆ finiteReflectedAxialRows S := by
  let label (n : ℤ) := if 0 ≤ n then n else -1-n
  let S := retainedPositiveLabels ∪ (J.image label).filter (fun r => 1 ≤ r)
  refine ⟨S, ?_, Finset.subset_union_left, ?_⟩
  · intro n hn
    rcases Finset.mem_union.mp hn with hn | hn
    · simp [retainedPositiveLabels] at hn
      omega
    · exact (Finset.mem_filter.mp hn).2
  · intro n hn
    have h₀ : 0 ≤ label n := by
      dsimp [label]
      split <;> omega
    have hS : label n ∈ insert 0 S := by
      by_cases h : label n = 0
      · simp [h]
      · apply Finset.mem_insert_of_mem
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hn, by omega⟩)
    apply (mem_finiteReflectedAxialRows S n).mpr
    refine ⟨label n, hS, ?_⟩
    by_cases h : 0 ≤ n
    · exact ⟨false, by simp [label,outerLabel,h]⟩
    · exact ⟨true, by simp [label,outerLabel,h]⟩

/-- To check a signed lower estimate on finite physical support, it
is enough to use supports reflected across the half shift. -/
theorem finiteSignedLower_of_finiteReflectedAxialRows
    (e : ℝ) (β : TransversePhase) (width : ℤ) (L : formGraph 0 → ℝ)
    (h : ∀ (S : Finset ℤ), (∀ n ∈ S, 1 ≤ n) → retainedPositiveLabels ⊆ S →
      ∀ v : formGraph 0,
        AxialL2SupportedOn (finiteReflectedAxialRows S : Set ℤ) (formGraphValue 0 v) →
        L v + (∑ n ∈ finiteReflectedAxialRows S, if n < -width ∨ width ≤ n then
          axialTailTerm (formGraphValue 0 v) n else 0) ≤ dividedSignedForm e β v)
    (J : Finset ℤ) (v : formGraph 0) (hv : AxialL2SupportedOn (J : Set ℤ) (formGraphValue 0 v)) :
    L v + (∑ n ∈ J, if n < -width ∨ width ≤ n then
      axialTailTerm (formGraphValue 0 v) n else 0) ≤ dividedSignedForm e β v := by
  obtain ⟨S, hS, hRet, hJ⟩ := exists_finiteReflectedAxialRows_superset J
  have hvS : AxialL2SupportedOn (finiteReflectedAxialRows S : Set ℤ) (formGraphValue 0 v) :=
    fun n hn => hv n (fun hmem => hn (hJ hmem))
  rw [← axialExteriorTail_eq_finite J hv width,
    axialExteriorTail_eq_finite _ hvS width]
  exact h S hS hRet v hvS

end PeriodicAcoustic.Class59
