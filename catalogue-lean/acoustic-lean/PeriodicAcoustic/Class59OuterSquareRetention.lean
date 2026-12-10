import PeriodicAcoustic.Class59OuterSignedEntries

/-! Exact finite Gram identities and positive output retention for the
three Class 59 outer squares. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class59

private theorem squareDegree_pos (a : Fin 3) : 0 < retainedSquareDegree a := by
  have h : ∀ a : Fin 3, 0 < retainedSquareDegree a := by decide +kernel
  exact h a

private theorem squareDegree_le (a : Fin 3) : retainedSquareDegree a ≤ 2 := by
  have h : ∀ a : Fin 3, retainedSquareDegree a ≤ 2 := by decide +kernel
  exact h a

private theorem squarePhaseOnSide_norm (a : Fin 3) (s : Bool) (y : Class43.TransverseCell) :
    ‖retainedSquarePhaseOnSide a s y‖ = 1 := by
  fin_cases a <;> cases s <;>
    simp [retainedSquarePhaseOnSide,retainedSquarePhase]

private theorem outerSquareWeight_nonneg (a : Fin 3) {n : ℤ} (hn : 1 ≤ n)
    (y : Class43.TransverseCell) : 0 ≤ outerSquareWeight a n y := by
  have hc : ‖(fourier 1 (y 0) : ℂ)‖ = 1 := by rw [fourier_apply,Circle.norm_coe]
  have hh := (Complex.abs_re_le_norm (fourier 1 (y 0))).trans_eq hc
  have hLoss : 0 ≤ axialCosineLoss y := by unfold axialCosineLoss; linarith only [(abs_le.mp hh).2]
  have hCoeff : 0 ≤ retainedSquareCoeff a y := by
    fin_cases a <;> (simp [retainedSquareCoeff]; positivity)
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hd : (retainedSquareDegree a : ℝ) ≤ 2 := by exact_mod_cast squareDegree_le a
  unfold outerSquareWeight axialMomentumReal
  exact mul_nonneg (mul_nonneg (by norm_num) hCoeff) (by linarith)

def outerSquareRowValue (a : Fin 3) (s : Bool) (y : Class43.TransverseCell) (o n : ℤ) : ℂ :=
  (if o = n then 1 else 0) +
    if o = n+(retainedSquareDegree a : ℤ) then retainedSquarePhaseOnSide a s y else 0

private theorem weightedDoubleDelta (R : Finset ℤ) (w : ℤ → ℂ) {x : ℤ} (hx : x ∈ R)
    (z : ℤ) (b c : ℂ) :
    (∑ o ∈ R, w o*(if o = x then b else 0)*(if o = z then c else 0)) =
      if x = z then w x*b*c else 0 := by
  rw [Finset.sum_eq_single_of_mem x hx]
  · by_cases h : x = z <;> simp [h]
  · intro o _ ho
    simp [ho]

theorem outerSquareEntry_eq_gram (a : Fin 3) (s : Bool) (y : Class43.TransverseCell)
    (R : Finset ℤ) (n m : ℤ) (hn : n ∈ R) (hnd : n+(retainedSquareDegree a : ℤ) ∈ R) :
    outerSquareEntry a s n m y =
      ∑ o ∈ R, (outerSquareWeight a o y : ℂ) *
        conj (outerSquareRowValue a s y o n)*outerSquareRowValue a s y o m := by
  let d : ℤ := retainedSquareDegree a
  let φ := retainedSquarePhaseOnSide a s y
  let w (o : ℤ) := (outerSquareWeight a o y : ℂ)
  have hd : 0 < d := by
    dsimp only [d]
    exact_mod_cast squareDegree_pos a
  have hnorm : conj φ*φ = 1 := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,squarePhaseOnSide_norm]
    norm_num
  have hnd' : n+d ∈ R := hnd
  change outerSquareEntry a s n m y = ∑ o ∈ R, w o*
    conj ((if o = n then 1 else 0) + if o = n+d then φ else 0)*
    ((if o = m then 1 else 0) + if o = m+d then φ else 0)
  have hConj (o : ℤ) : conj ((if o = n then 1 else 0) + if o = n+d then φ else 0) =
      (if o = n then 1 else 0) + if o = n+d then conj φ else 0 := by
    rw [map_add]
    congr 1
    · by_cases h₁ : o = n <;> simp [h₁]
    · by_cases h₂ : o = n+d <;> simp [h₂]
  simp only [hConj,mul_add,add_mul,Finset.sum_add_distrib]
  rw [weightedDoubleDelta R w hn,weightedDoubleDelta R w hnd',
    weightedDoubleDelta R w hn,weightedDoubleDelta R w hnd']
  change (if n = m then ((outerSquareWeight a n y+outerSquareWeight a (n+d) y : ℝ) : ℂ)
    else if n-m = d then w n*φ else if n-m = -d then w m*conj φ else 0) = _
  rw [Complex.ofReal_add]
  change (if n = m then w n+w (n+d)
    else if n-m = d then w n*φ else if n-m = -d then w m*conj φ else 0) = _
  by_cases h : n = m
  · subst m
    rw [ite_eq_left rfl,ite_eq_left rfl,ite_eq_right (show n+d ≠ n by omega),
      ite_eq_right (show n ≠ n+d by omega),ite_eq_left rfl]
    simp only [mul_one,add_zero,zero_add,mul_assoc,hnorm]
  · by_cases hp : n-m = d
    · have h₁ : n = m+d := by omega
      have h₂ : n+d ≠ m := by omega
      have h₃ : n+d ≠ m+d := by omega
      rw [ite_eq_right h,ite_eq_left hp,ite_eq_right h,ite_eq_right h₂,ite_eq_left h₁,
        ite_eq_right h₃]
      simp
    · by_cases hm : n-m = -d
      · have h₁ : n ≠ m+d := by omega
        have h₂ : n+d = m := by omega
        have h₃ : n+d ≠ m+d := by omega
        rw [ite_eq_right h,ite_eq_right hp,ite_eq_left hm,ite_eq_right h,ite_eq_left h₂,
          ite_eq_right h₁,ite_eq_right h₃,h₂]
        simp
      · have h₁ : n ≠ m+d := by omega
        have h₂ : n+d ≠ m := by omega
        have h₃ : n+d ≠ m+d := by omega
        simp only [h,hp,hm,h₁,h₂,h₃,ite_false,add_zero]

private theorem outerSquare_singleOutput (a : Fin 3) (s : Bool) (y : Class43.TransverseCell)
    (o : ℤ) (S : Finset ℤ) (u : ℤ → ℂ) :
    (∑ n ∈ S, ∑ m ∈ S, conj (u n)*((outerSquareWeight a o y : ℂ)*
        conj (outerSquareRowValue a s y o n)*outerSquareRowValue a s y o m)*u m) =
      (outerSquareWeight a o y : ℂ) *
        ((‖∑ n ∈ S, outerSquareRowValue a s y o n*u n‖^2 : ℝ) : ℂ) := by
  let v (n : ℤ) := outerSquareRowValue a s y o n*u n
  calc
    _ = ∑ n ∈ S, ∑ m ∈ S, (outerSquareWeight a o y : ℂ)*(conj (v n)*v m) := by
      apply Finset.sum_congr rfl
      intro n _
      apply Finset.sum_congr rfl
      intro m _
      simp only [v,map_mul]
      ring
    _ = (outerSquareWeight a o y : ℂ)*((∑ n ∈ S, conj (v n))*(∑ m ∈ S, v m)) := by
      simp only [Finset.mul_sum,Finset.sum_mul]
      exact Finset.sum_comm
    _ = _ := by rw [← map_sum,mul_comm (conj (∑ i ∈ S, v i)),Complex.mul_conj,Complex.normSq_eq_norm_sq]

/-- The exact quadratic form of an outer square is the weighted sum of
all reached outputs. -/
theorem outerSquare_quadratic_eq_gram (a : Fin 3) (s : Bool) (y : Class43.TransverseCell)
    (S R : Finset ℤ) (hS : S ⊆ R)
    (hShift : ∀ n ∈ S, n+(retainedSquareDegree a : ℤ) ∈ R) (u : ℤ → ℂ) :
    (∑ n ∈ S, ∑ m ∈ S, conj (u n)*outerSquareEntry a s n m y*u m) =
      ∑ o ∈ R, (outerSquareWeight a o y : ℂ) *
        ((‖∑ n ∈ S, outerSquareRowValue a s y o n*u n‖^2 : ℝ) : ℂ) := by
  let term (o n m : ℤ) := conj (u n)*((outerSquareWeight a o y : ℂ)*
    conj (outerSquareRowValue a s y o n)*outerSquareRowValue a s y o m)*u m
  calc
    _ = ∑ n ∈ S, ∑ m ∈ S, ∑ o ∈ R, term o n m := by
      apply Finset.sum_congr rfl
      intro n hn
      apply Finset.sum_congr rfl
      intro m _
      rw [outerSquareEntry_eq_gram a s y R n m (hS hn) (hShift n hn)]
      simp only [Finset.mul_sum,Finset.sum_mul,term]
    _ = ∑ n ∈ S, ∑ o ∈ R, ∑ m ∈ S, term o n m := by
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ o ∈ R, ∑ n ∈ S, ∑ m ∈ S, term o n m := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun o _ => outerSquare_singleOutput a s y o S u)

/-- Keep exactly outputs 1, 2, 3 in each of the three source squares. -/
theorem outerSquare_quadratic_ge_retained (a : Fin 3) (s : Bool) (y : Class43.TransverseCell)
    (S : Finset ℤ) (hS : ∀ n ∈ S, 1 ≤ n) (u : ℤ → ℂ) :
    (∑ o ∈ ({1,2,3} : Finset ℤ), outerSquareWeight a o y*
        ‖∑ n ∈ S, outerSquareRowValue a s y o n*u n‖^2) ≤
      (∑ n ∈ S, ∑ m ∈ S, conj (u n)*outerSquareEntry a s n m y*u m).re := by
  let F : Finset ℤ := {1,2,3}
  let R := (S ∪ S.image (fun n => n+(retainedSquareDegree a : ℤ))) ∪ F
  have hR (o : ℤ) (ho : o ∈ R) : 1 ≤ o := by
    rcases Finset.mem_union.mp ho with ho | ho
    · rcases Finset.mem_union.mp ho with hn | hi
      · exact hS o hn
      · obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hi
        have hn' := hS n hn
        omega
    · simp [F] at ho
      omega
  rw [outerSquare_quadratic_eq_gram a s y S R
    (Finset.subset_union_left.trans Finset.subset_union_left)
    (fun n hn => Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hn))),
    Complex.re_sum]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  apply Finset.sum_le_sum_of_subset_of_nonneg (show F ⊆ R from Finset.subset_union_right)
  intro o ho _
  exact mul_nonneg (outerSquareWeight_nonneg a (hR o ho) y) (sq_nonneg _)

end PeriodicAcoustic.Class59
