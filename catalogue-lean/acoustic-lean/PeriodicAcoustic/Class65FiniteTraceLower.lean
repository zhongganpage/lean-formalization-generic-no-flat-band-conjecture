import PeriodicAcoustic.Class65OuterTrace
import PeriodicAcoustic.Class65CenteredTrace

/-! The exact finite signed trace lower bound at both Class 65 heights. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class65

open Class59

theorem mem_outerTracePanel_of_le {n : ℤ} {depth : ℕ}
    (hn : 1 ≤ n) (hd : n ≤ (depth : ℤ)) : n ∈ outerTracePanel depth := by
  by_cases h : n % 2 = 0
  · apply Finset.mem_union_right
    refine mem_parityChain.mpr ⟨((n-2)/2).toNat, by omega, by omega⟩
  · apply Finset.mem_union_left
    refine mem_parityChain.mpr ⟨((n-1)/2).toNat, by omega, by omega⟩

theorem exists_outerTracePanel_superset (S : Finset ℤ) (hS : ∀ n ∈ S, 1 ≤ n) :
    ∃ d : ℕ, 30 ≤ d ∧ S ⊆ outerTracePanel d := by
  refine ⟨30+∑ n ∈ S, n.natAbs, by omega, ?_⟩
  intro n hn
  have hBound := Finset.single_le_sum (f := fun j : ℤ => j.natAbs) (fun _ _ => Nat.zero_le _) hn
  exact mem_outerTracePanel_of_le (hS n hn) (by have := hS n hn; omega)

private theorem axialCenter_outerLabel_iff (s : Bool) (n : ℤ) (hn : 0 ≤ n) :
    axialCenter (outerLabel s n) ↔ n = 0 := by
  cases s <;> simp only [outerLabel, ite_true, Bool.false_eq_true, ite_false, axialCenter] <;> omega

private theorem nonneg_of_mem_insert {S : Finset ℤ} (hS : ∀ n ∈ S, 1 ≤ n)
    {n : ℤ} (hn : n ∈ insert 0 S) : 0 ≤ n := by
  rcases Finset.mem_insert.mp hn with rfl | hn
  · exact le_rfl
  · exact (by norm_num : (0 : ℤ) ≤ 1).trans (hS n hn)

private theorem outerFiltered_eq (S : Finset ℤ) (hS : ∀ n ∈ S, 1 ≤ n)
    (g : Bool → ℤ → ℤ → ℂ) :
    (∑ s : Bool, ∑ n ∈ insert 0 S, ∑ t : Bool, ∑ m ∈ insert 0 S,
      if n ≠ 0 ∧ m ≠ 0 ∧ s = t then g s n m else 0) =
      ∑ s : Bool, ∑ n ∈ S, ∑ m ∈ S, g s n m := by
  have h0 : (0 : ℤ) ∉ S := fun hn => (by norm_num : ¬ (1 : ℤ) ≤ 0) (hS 0 hn)
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_insert h0]
  simp only [ne_self_iff_false, false_and, ite_false, Finset.sum_const_zero, zero_add]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ s)]
  · rw [Finset.sum_insert h0]
    simp only [ne_self_iff_false, and_false, false_and, ite_false, zero_add]
    apply Finset.sum_congr rfl
    intro m hm
    have hne : n ≠ 0 := by have := hS n hn; omega
    have hme : m ≠ 0 := by have := hS m hm; omega
    simp [hne,hme]
  · intro t _ ht
    simp [Ne.symm ht]

private def retainedLabels : Finset ℤ := Finset.Icc (-4) 3

private theorem retainedLabels_image :
    (Finset.univ : Finset RetainedRow).image retainedLabel = retainedLabels := by decide +kernel

private theorem retainedLabel_injective : Function.Injective retainedLabel := by decide +kernel

private theorem retainedLabels_subset (depth : ℕ) :
    retainedLabels ⊆ finiteReflectedAxialRows (outerTracePanel depth) := by
  have hPos (n : ℤ) (hn : 0 ≤ n) (hn' : n ≤ 3) : n ∈ insert 0 (outerTracePanel depth) := by
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl
    · simp
    · exact Finset.mem_insert_of_mem (one_mem_outerTracePanel depth)
    · exact Finset.mem_insert_of_mem (two_mem_outerTracePanel depth)
    · exact Finset.mem_insert_of_mem (three_mem_outerTracePanel depth)
  intro n hn
  have h := Finset.mem_Icc.mp hn
  apply (mem_finiteReflectedAxialRows _ n).mpr
  by_cases hp : 0 ≤ n
  · exact ⟨n,hPos n hp h.2,false,rfl⟩
  · exact ⟨-1-n,hPos _ (by omega) (by omega),true,by simp [outerLabel]⟩

namespace DetuningRegime

private theorem centeredEntry_zero_outside_left (p : DetuningRegime) (y : Class43.TransverseCell)
    (n m : ℤ) (hn : n ∉ retainedLabels) : p.centeredEntry y n m = 0 := by
  unfold centeredEntry
  split
  · rename_i h
    simp only [axialCenter] at h
    rw [p.signedAxialEntry_zero_far y _ _ (by
      simp only [retainedLabels, Finset.mem_Icc] at hn
      omega)]
  · rfl

private theorem centeredEntry_zero_outside_right (p : DetuningRegime) (y : Class43.TransverseCell)
    (n m : ℤ) (hm : m ∉ retainedLabels) : p.centeredEntry y n m = 0 := by
  unfold centeredEntry
  split
  · rename_i h
    simp only [axialCenter] at h
    rw [p.signedAxialEntry_zero_far y _ _ (by
      simp only [retainedLabels, Finset.mem_Icc] at hm
      omega)]
  · rfl

private theorem centeredForm_eq_sum (p : DetuningRegime) (y : Class43.TransverseCell)
    (u : ℤ → ℂ) (J : Finset ℤ) (hJ : retainedLabels ⊆ J) :
    (∑ n ∈ J, ∑ m ∈ J, conj (u n)*p.centeredEntry y n m*u m) = p.centeredForm y u := by
  let A (n m : ℤ) := conj (u n)*p.centeredEntry y n m*u m
  have hRow (f : ℤ → ℂ) : (∑ i : RetainedRow, f (retainedLabel i)) = ∑ n ∈ retainedLabels, f n := by
    rw [← retainedLabels_image, Finset.sum_image]
    exact fun a _ b _ h => retainedLabel_injective h
  change (∑ n ∈ J, ∑ m ∈ J, A n m) = ∑ i : RetainedRow, ∑ j : RetainedRow, A (retainedLabel i) (retainedLabel j)
  rw [hRow (fun n => ∑ j : RetainedRow, A n (retainedLabel j))]
  simp_rw [hRow]
  calc
    _ = ∑ n ∈ retainedLabels, ∑ m ∈ J, A n m := by
      symm
      apply Finset.sum_subset hJ
      intro n _ hn
      exact Finset.sum_eq_zero (fun m _ => by simp [A, centeredEntry_zero_outside_left p y n m hn])
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n _
      symm
      apply Finset.sum_subset hJ
      intro m _ hm
      simp [A, centeredEntry_zero_outside_right p y n m hm]

private theorem split_pointwise_entry (p : DetuningRegime) (y : Class43.TransverseCell)
    (s t : Bool) (n m : ℤ) (hn : 0 ≤ n) (hm : 0 ≤ m) :
    p.signedAxialEntry y (outerLabel s n) (outerLabel t m) =
      p.centeredEntry y (outerLabel s n) (outerLabel t m) +
        if n ≠ 0 ∧ m ≠ 0 ∧ s = t then fullSignedAxialEntry y (outerLabel s n) (outerLabel s m)
        else 0 := by
  unfold centeredEntry
  simp only [axialCenter_outerLabel_iff s n hn, axialCenter_outerLabel_iff t m hm]
  by_cases h₁ : n = 0
  · simp [h₁]
  · by_cases h₂ : m = 0
    · simp [h₁,h₂]
    · by_cases hst : s = t
      · subst t
        simp [h₁,h₂,p.signedAxialEntry_outer y s (by omega : 1 ≤ n) (by omega : 1 ≤ m)]
      · have he : t = !s := by cases s <;> cases t <;> simp_all
        simp [h₁,h₂,he,p.signedAxialEntry_cross_outer y s (by omega : 1 ≤ n) (by omega : 1 ≤ m)]

/-- The actual finite signed form splits into the common outer halves
and the height-dependent literal center. -/
theorem finiteSignedForm_eq_center_and_outer (p : DetuningRegime) (y : Class43.TransverseCell)
    (u : ℤ → ℂ) (depth : ℕ) :
    let S := outerTracePanel depth
    let J := finiteReflectedAxialRows S
    (∑ n ∈ J, ∑ m ∈ J, conj (u n)*p.signedAxialEntry y n m*u m).re =
      (p.centeredForm y u).re+∑ s : Bool, outerSignedForm s y S (fun n => u (outerLabel s n)) := by
  dsimp only
  let S := outerTracePanel depth
  let J := finiteReflectedAxialRows S
  have hS : ∀ n ∈ S, 1 ≤ n := fun _ => outerTracePanel_pos
  let A (s : Bool) (n m : ℤ) :=
    conj (u (outerLabel s n))*fullSignedAxialEntry y (outerLabel s n) (outerLabel s m)*u (outerLabel s m)
  have he : (∑ n ∈ J, ∑ m ∈ J, conj (u n)*p.signedAxialEntry y n m*u m) =
      (∑ n ∈ J, ∑ m ∈ J, conj (u n)*p.centeredEntry y n m*u m)+(∑ s : Bool, ∑ n ∈ S, ∑ m ∈ S, A s n m) := by
    simp_rw [J, sum_finiteReflectedAxialRows S hS]
    rw [← outerFiltered_eq S hS A]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro n hn
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro m hm
    rw [p.split_pointwise_entry y s t n m (nonneg_of_mem_insert hS hn) (nonneg_of_mem_insert hS hm)]
    by_cases h : n ≠ 0 ∧ m ≠ 0 ∧ s = t
    · rw [h.2.2]
      simp [h.1,h.2.1,A,mul_add,add_mul]
    · simp [h]
  change (∑ n ∈ J, ∑ m ∈ J, conj (u n)*p.signedAxialEntry y n m*u m).re =
    (p.centeredForm y u).re+∑ s : Bool, outerSignedForm s y S (fun n => u (outerLabel s n))
  rw [he, p.centeredForm_eq_sum y u J (retainedLabels_subset depth), Complex.add_re, Complex.re_sum]
  rfl

def halfTraceDiagonal (p : DetuningRegime) (u : ℤ → ℂ) : ℝ :=
  p.diagonal 0*‖u 0‖^2+p.diagonal 1*‖u 1‖^2+p.diagonal 2*‖u 2‖^2+
    p.diagonal 3*‖u 3‖^2+p.diagonal 4*‖u 4‖^2

def traceDiagonal (p : DetuningRegime) (u : ℤ → ℂ) : ℝ :=
  ∑ s : Bool, p.halfTraceDiagonal (fun n => u (outerLabel s n))

/-- Exact Class 65 trace inequality on a reflected finite panel with the
two opposite-sign center crossings kept as their literal signed form. -/
theorem finiteSignedForm_ge_trace_add_removedCenter (p : DetuningRegime)
    (y : Class43.TransverseCell) (u : ℤ → ℂ) (depth : ℕ) (hDepth : p = .pointSix → 30 ≤ depth) :
    p.traceDiagonal u+p.removedCenterForm y u ≤
      (∑ n ∈ finiteReflectedAxialRows (outerTracePanel depth),
        ∑ m ∈ finiteReflectedAxialRows (outerTracePanel depth),
          conj (u n)*p.signedAxialEntry y n m*u m).re := by
  rw [p.finiteSignedForm_eq_center_and_outer y u depth, p.centeredForm_decompose]
  let v (s : Bool) (n : ℤ) := u (outerLabel s n)
  let D₃ := (p.traceThreeMilli : ℝ)/1000
  let D₄ := (p.traceFourMilli : ℝ)/1000
  have hY (s : Bool) := p.diagonal_le_trace_quadratic (‖v s 0‖) (‖v s 1‖)
    (‖v s 2‖) (‖v s 3‖) (‖v s 4‖) (D₃ := D₃) (D₄ := D₄) le_rfl le_rfl
  have hOuter (s : Bool) := outerSignedForm_ge_trace p s y depth hDepth (v s)
  have hFirst := p.firstCenterForm_with_outer_charge_ge y u
  have hSame := p.sameSignCenterForm_lower y u
  have hYabs (s : Bool) :
      p.halfTraceDiagonal (v s) ≤ ‖v s 0‖^2+3*‖v s 1‖^2+5*‖v s 2‖^2+D₃*‖v s 3‖^2+D₄*‖v s 4‖^2-
        2*((147/100)*‖v s 0‖*‖v s 2‖+(245/100)*‖v s 1‖*‖v s 3‖+(343/100)*‖v s 2‖*‖v s 4‖) := by
    simpa [halfTraceDiagonal, abs_of_nonneg (norm_nonneg _)] using hY s
  have hOuterTrue := hOuter true
  have hOuterFalse := hOuter false
  have hTrue := hYabs true
  have hFalse := hYabs false
  simp only [traceDiagonal, v, Fintype.sum_bool, outerLabel, ite_true, Bool.false_eq_true, ite_false]
    at hOuterTrue hOuterFalse hTrue hFalse ⊢
  norm_num only [Int.reduceNeg, Int.reduceSub, Int.sub_zero, D₃, D₄] at hOuterTrue hOuterFalse hTrue hFalse ⊢
  linarith only [hOuterTrue,hOuterFalse,hTrue,hFalse,hFirst,hSame]

end DetuningRegime
end PeriodicAcoustic.Class65
