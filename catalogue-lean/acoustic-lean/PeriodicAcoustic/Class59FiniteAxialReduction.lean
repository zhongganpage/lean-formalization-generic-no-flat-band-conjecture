import PeriodicAcoustic.Class59CenteredSignedEntries
import PeriodicAcoustic.Class59OuterSignedEntries

/-! Split any finite reflected axial panel into its exact centered
eight-row part and its two independent outer signed blocks. -/

noncomputable section

open Matrix UnitAddTorus
open scoped BigOperators ComplexConjugate Matrix

namespace PeriodicAcoustic.Class59

def retainedPositiveLabels : Finset ℤ := {1,2,3}

def retainedNonnegativeLabels : Finset ℤ := insert 0 retainedPositiveLabels

def finiteReflectedAxialRows (S : Finset ℤ) : Finset ℤ :=
  ((insert 0 S).product (Finset.univ : Finset Bool)).image (fun i => outerLabel i.2 i.1)

theorem mem_finiteReflectedAxialRows (S : Finset ℤ) (n : ℤ) :
    n ∈ finiteReflectedAxialRows S ↔ ∃ r ∈ insert 0 S, ∃ s : Bool, outerLabel s r = n := by
  constructor
  · intro hIn
    unfold finiteReflectedAxialRows at hIn
    obtain ⟨⟨r,s⟩,hPair,hEq⟩ := Finset.mem_image.mp hIn
    have hmem := (Finset.mem_product :
      (r,s) ∈ (insert 0 S) ×ˢ (Finset.univ : Finset Bool) ↔
        r ∈ insert 0 S ∧ s ∈ (Finset.univ : Finset Bool)).mp hPair
    exact ⟨r,hmem.1,s,hEq⟩
  · rintro ⟨r,hr,s,rfl⟩
    exact Finset.mem_image.mpr ⟨(r,s),Finset.mem_product.mpr ⟨hr,Finset.mem_univ _⟩,rfl⟩

private theorem axialLabel_nonneg_of_mem {S : Finset ℤ} (hS : ∀ n ∈ S, 1 ≤ n)
    {n : ℤ} (hn : n ∈ insert 0 S) : 0 ≤ n := by
  rcases Finset.mem_insert.mp hn with rfl | hn
  · exact le_rfl
  · exact (by norm_num : (0 : ℤ) ≤ 1).trans (hS n hn)

theorem sum_finiteReflectedAxialRows {X : Type*} [AddCommMonoid X]
    (S : Finset ℤ) (hS : ∀ n ∈ S, 1 ≤ n) (f : ℤ → X) :
    (∑ n ∈ finiteReflectedAxialRows S, f n) = ∑ s : Bool, ∑ n ∈ insert 0 S, f (outerLabel s n) := by
  unfold finiteReflectedAxialRows
  rw [Finset.sum_image]
  · exact (Finset.sum_product (insert 0 S) (Finset.univ : Finset Bool)
      (fun x => f (outerLabel x.2 x.1))).trans Finset.sum_comm
  · rintro ⟨n,s⟩ hn ⟨m,t⟩ hm h
    have hmem {n : ℤ} {s : Bool} (h : (n,s) ∈ (insert 0 S).product (Finset.univ : Finset Bool)) :
        n ∈ insert 0 S := (Finset.mem_product : (n,s) ∈ (insert 0 S) ×ˢ (Finset.univ : Finset Bool) ↔ _).mp h |>.1
    have h₁ := axialLabel_nonneg_of_mem hS (hmem hn)
    have h₂ := axialLabel_nonneg_of_mem hS (hmem hm)
    cases s <;> cases t <;> simp [outerLabel] at h ⊢ <;> omega

private theorem axialCenter_outerLabel_iff (s : Bool) (n : ℤ) (hn : 0 ≤ n) :
    axialCenter (outerLabel s n) ↔ n = 0 := by
  cases s <;> simp only [outerLabel,ite_true,Bool.false_eq_true,ite_false,axialCenter] <;> omega

private theorem fullSignedEntry_split (y : Class43.TransverseCell) (s t : Bool)
    (n m : ℤ) (hn : 0 ≤ n) (hm : 0 ≤ m) :
    fullSignedAxialEntry y (outerLabel s n) (outerLabel t m) =
      centeredSignedEntry y (outerLabel s n) (outerLabel t m) +
        if n ≠ 0 ∧ m ≠ 0 ∧ s = t then fullSignedAxialEntry y (outerLabel s n) (outerLabel t m) else 0 := by
  unfold centeredSignedEntry
  simp only [axialCenter_outerLabel_iff s n hn,axialCenter_outerLabel_iff t m hm]
  by_cases h₁ : n = 0
  · simp [h₁]
  · by_cases h₂ : m = 0
    · simp [h₁,h₂]
    · by_cases h₃ : s = t
      · simp [h₁,h₂,h₃]
      · have hT : t = !s := by cases s <;> cases t <;> simp_all
        have hZero : fullSignedAxialEntry y (outerLabel s n) (outerLabel t m) = 0 := by
          rw [hT,fullSignedAxialEntry,differentOuterAxialEntry_zero (by omega) (by omega),mul_zero]
        simp [h₁,h₂,h₃,hZero]

private theorem outerLabel_outside (s : Bool) (n : ℤ) (hn : 4 ≤ n) :
    outerLabel s n < -4 ∨ 4 ≤ outerLabel s n := by
  cases s <;> simp [outerLabel] <;> omega

def centeredQuadratic (y : Class43.TransverseCell) (u : ℤ → ℂ) : ℂ :=
  ∑ i : RetainedRow, ∑ j : RetainedRow, conj (u (retainedLabel i))*
    centeredSignedEntry y (retainedLabel i) (retainedLabel j)*u (retainedLabel j)

private theorem centeredQuadratic_eq_reflected_sum (y : Class43.TransverseCell) (u : ℤ → ℂ) :
    centeredQuadratic y u = ∑ s : Bool, ∑ r ∈ retainedNonnegativeLabels,
      ∑ t : Bool, ∑ m ∈ retainedNonnegativeLabels,
        conj (u (outerLabel s r))*centeredSignedEntry y (outerLabel s r) (outerLabel t m)*u (outerLabel t m) := by
  have hRetained (i : RetainedRow) : retainedLabel i = outerLabel i.2 (i.1.val : ℤ) := rfl
  have hFour (f : ℤ → ℂ) : (∑ i : Fin 4, f i.val) = ∑ n ∈ retainedNonnegativeLabels, f n := by
    simp [Fin.sum_univ_four,retainedNonnegativeLabels,retainedPositiveLabels,add_assoc]
  unfold centeredQuadratic
  simp only [Fintype.sum_prod_type,hRetained]
  calc
    _ = ∑ s : Bool, ∑ r : Fin 4, ∑ t : Bool, ∑ m : Fin 4,
        conj (u (outerLabel s r.val))*centeredSignedEntry y (outerLabel s r.val) (outerLabel t m.val)*
          u (outerLabel t m.val) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro r _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      calc
        _ = ∑ r ∈ retainedNonnegativeLabels, ∑ t : Bool, ∑ m : Fin 4,
            conj (u (outerLabel s r))*centeredSignedEntry y (outerLabel s r) (outerLabel t m.val)*
              u (outerLabel t m.val) := hFour _
        _ = _ := by
          apply Finset.sum_congr rfl
          intro r _
          apply Finset.sum_congr rfl
          intro t _
          exact hFour (fun m : ℤ =>
            conj (u (outerLabel s r))*centeredSignedEntry y (outerLabel s r) (outerLabel t m)*u (outerLabel t m))

private theorem centered_sum_eq (S : Finset ℤ) (hS : ∀ n ∈ S, 1 ≤ n)
    (hRet : retainedPositiveLabels ⊆ S) (y : Class43.TransverseCell) (u : ℤ → ℂ) :
    (∑ s : Bool, ∑ r ∈ insert 0 S, ∑ t : Bool, ∑ m ∈ insert 0 S,
        conj (u (outerLabel s r))*centeredSignedEntry y (outerLabel s r) (outerLabel t m)*u (outerLabel t m)) =
      centeredQuadratic y u := by
  have hSub : retainedNonnegativeLabels ⊆ insert 0 S := Finset.insert_subset_insert 0 hRet
  have hFar {n : ℤ} (hn : n ∈ insert 0 S) (hNot : n ∉ retainedNonnegativeLabels) : 4 ≤ n := by
    have hNonneg := axialLabel_nonneg_of_mem hS hn
    simp [retainedNonnegativeLabels,retainedPositiveLabels] at hNot
    omega
  rw [centeredQuadratic_eq_reflected_sum]
  apply Finset.sum_congr rfl
  intro s _
  symm
  refine (Finset.sum_congr rfl ?_).trans (Finset.sum_subset hSub ?_)
  · intro r _
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_subset hSub
    intro m hm hNot
    rw [centeredSignedEntry_zero_outside_right y _ _ (outerLabel_outside t m (hFar hm hNot)),
      mul_zero,zero_mul]
  · intro r hr hNot
    apply Finset.sum_eq_zero
    intro t _
    apply Finset.sum_eq_zero
    intro m _
    rw [centeredSignedEntry_zero_outside_left y _ _ (outerLabel_outside s r (hFar hr hNot)),
      mul_zero,zero_mul]

private theorem outer_filtered_sum_eq (S : Finset ℤ) (hS : ∀ n ∈ S, 1 ≤ n)
    (y : Class43.TransverseCell) (u : ℤ → ℂ) :
    (∑ s : Bool, ∑ r ∈ insert 0 S, ∑ t : Bool, ∑ m ∈ insert 0 S,
      if r ≠ 0 ∧ m ≠ 0 ∧ s = t then
        conj (u (outerLabel s r))*fullSignedAxialEntry y (outerLabel s r) (outerLabel t m)*u (outerLabel t m)
      else 0) =
      ∑ s : Bool, ∑ r ∈ S, ∑ m ∈ S,
        conj (u (outerLabel s r))*fullSignedAxialEntry y (outerLabel s r) (outerLabel s m)*u (outerLabel s m) := by
  have h₀ : (0:ℤ) ∉ S := by intro h; have := hS 0 h; omega
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_insert h₀]
  simp only [ne_self_iff_false,false_and,ite_false,Finset.sum_const_zero,zero_add]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ s)]
  · rw [Finset.sum_insert h₀]
    simp only [ne_self_iff_false,and_false,false_and,ite_false,zero_add]
    apply Finset.sum_congr rfl
    intro m hm
    have hn : r ≠ 0 := by have := hS r hr; omega
    have hm' : m ≠ 0 := by have := hS m hm; omega
    simp [hn,hm']
  · intro t _ ht
    simp [Ne.symm ht]

/-- The finite axial signed pairing decomposes exactly into its retained
centered part and the two same-side outer blocks. -/
theorem finiteReflectedSignedQuadratic_split (S : Finset ℤ) (hS : ∀ n ∈ S, 1 ≤ n)
    (hRet : retainedPositiveLabels ⊆ S) (y : Class43.TransverseCell) (u : ℤ → ℂ) :
    (∑ r ∈ finiteReflectedAxialRows S, ∑ m ∈ finiteReflectedAxialRows S,
        conj (u r)*fullSignedAxialEntry y r m*u m) =
      centeredQuadratic y u + ∑ s : Bool, ∑ r ∈ S, ∑ m ∈ S,
        conj (u (outerLabel s r))*fullSignedAxialEntry y (outerLabel s r) (outerLabel s m)*u (outerLabel s m) := by
  simp_rw [sum_finiteReflectedAxialRows S hS]
  calc
    _ = ∑ s : Bool, ∑ r ∈ insert 0 S, ∑ t : Bool, ∑ m ∈ insert 0 S,
        (conj (u (outerLabel s r))*centeredSignedEntry y (outerLabel s r) (outerLabel t m)*
          u (outerLabel t m) +
        if r ≠ 0 ∧ m ≠ 0 ∧ s = t then
          conj (u (outerLabel s r))*fullSignedAxialEntry y (outerLabel s r) (outerLabel t m)*u (outerLabel t m)
        else 0) := by
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro r hr
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro m hm
      nth_rw 1 [fullSignedEntry_split y s t r m (axialLabel_nonneg_of_mem hS hr)
        (axialLabel_nonneg_of_mem hS hm)]
      by_cases h : r ≠ 0 ∧ m ≠ 0 ∧ s = t <;> simp [h,mul_add,add_mul]
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      rw [centered_sum_eq S hS hRet y u,outer_filtered_sum_eq S hS y u]

end PeriodicAcoustic.Class59
