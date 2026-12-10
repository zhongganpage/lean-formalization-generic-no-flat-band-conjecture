import PeriodicAcoustic.Class59FiniteAxialReduction
import PeriodicAcoustic.Class59OuterTailReduction

/-! The pointwise signed bound on a finite reflected axial panel:
the literal eight-row retained form and the positive exterior baseline. -/

noncomputable section

open Matrix UnitAddTorus
open scoped BigOperators ComplexConjugate Matrix

namespace PeriodicAcoustic.Class59

private def outerDiagonal (y : Class43.TransverseCell) (i : RetainedRow) : ℝ :=
  if i.1 = 0 then 0 else 2*axialMomentumReal i.1.val*signedBaseline y

private def centerMatrix (y : Class43.TransverseCell) : Matrix RetainedRow RetainedRow ℂ :=
  fun i j => centeredSignedEntry y (retainedLabel i) (retainedLabel j)

private theorem retainedSignedMatrix_eq_parts (y : Class43.TransverseCell) :
    retainedSignedMatrix y = centerMatrix y + diagonal (fun i => (outerDiagonal y i : ℂ)) +
      ∑ a : Fin 3, ∑ out : RetainedRow, retainedSquareGram a out y := by
  have hDiag :
      diagonal (fun i => (retainedDiagonal y i : ℂ)) =
        diagonal (fun i : RetainedRow => if i.1 = 0 then (Class56.axialAverage y : ℂ) else 0) +
          diagonal (fun i => (outerDiagonal y i : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst j
      by_cases hi : i.1 = 0 <;> simp [retainedDiagonal,outerDiagonal,axialMomentumReal,hi]
    · simp [h]
  have hCenter :
      diagonal (fun i : RetainedRow => if i.1 = 0 then (Class56.axialAverage y : ℂ) else 0) +
        retainedCenterEntries y = centerMatrix y := by
    ext i j
    exact retainedCenterPart_eq_centeredSignedEntry y i j
  rw [retainedSignedMatrix,hDiag,← hCenter]
  abel

private theorem blockQuadratic_dotSum {ι : Type} [Fintype ι] (v : RetainedRow → ℂ)
    (f : ι → RetainedRow → ℂ) : star v ⬝ᵥ (∑ i, f i) = ∑ i, star v ⬝ᵥ f i := by
  simp only [dotProduct,Finset.sum_apply,Finset.mul_sum]
  exact Finset.sum_comm

private theorem retainedSignedMatrix_qf_parts (y : Class43.TransverseCell) (u : ℤ → ℂ) :
    let v := fun i : RetainedRow => u (retainedLabel i)
    (star v ⬝ᵥ (retainedSignedMatrix y *ᵥ v)).re =
      (centeredQuadratic y u).re + (∑ i, outerDiagonal y i*‖v i‖^2) +
        ∑ a : Fin 3, ∑ out : RetainedRow, retainedSquareWeight a out y*
          ‖∑ i, retainedSquareRow a out y i*v i‖^2 := by
  let v := fun i : RetainedRow => u (retainedLabel i)
  have hc : star v ⬝ᵥ (centerMatrix y *ᵥ v) = centeredQuadratic y u := by
    simp only [dotProduct,Matrix.mulVec,Pi.star_apply,Complex.star_def,centerMatrix,centeredQuadratic,
      Finset.mul_sum,v]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by rw [mul_assoc]))
  have hDiag :
      (star v ⬝ᵥ (diagonal (fun i => (outerDiagonal y i : ℂ)) *ᵥ v)).re =
        ∑ i, outerDiagonal y i*‖v i‖^2 := by
    simp only [Matrix.mulVec_diagonal,dotProduct,Pi.star_apply,Complex.star_def,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    have he : conj (v i)*((outerDiagonal y i : ℂ)*v i) =
        (outerDiagonal y i : ℂ)*(v i*conj (v i)) := by ring
    rw [he,Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_mul,Complex.ofReal_re]
  have hGram :
      (star v ⬝ᵥ ((∑ a : Fin 3, ∑ out : RetainedRow, retainedSquareGram a out y) *ᵥ v)).re =
        ∑ a : Fin 3, ∑ out : RetainedRow, retainedSquareWeight a out y*
          ‖∑ i, retainedSquareRow a out y i*v i‖^2 := by
    simp only [Matrix.sum_mulVec]
    rw [blockQuadratic_dotSum v (fun a : Fin 3 => ∑ i : RetainedRow, retainedSquareGram a i y *ᵥ v)]
    simp_rw [fun a : Fin 3 => blockQuadratic_dotSum v (fun i : RetainedRow => retainedSquareGram a i y *ᵥ v)]
    simp only [Complex.re_sum,retainedSquareGram_quadratic,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  change (star v ⬝ᵥ (retainedSignedMatrix y *ᵥ v)).re = (centeredQuadratic y u).re +
    (∑ i, outerDiagonal y i*‖v i‖^2) + ∑ a : Fin 3, ∑ out : RetainedRow,
      retainedSquareWeight a out y*‖∑ i, retainedSquareRow a out y i*v i‖^2
  simp only [retainedSignedMatrix_eq_parts,Matrix.add_mulVec,dotProduct_add,Complex.add_re,hc,hDiag,hGram]

private theorem outerDiagonal_sum (y : Class43.TransverseCell) (u : ℤ → ℂ) :
    (∑ i : RetainedRow, outerDiagonal y i*‖u (retainedLabel i)‖^2) =
      ∑ s : Bool, ∑ n ∈ retainedPositiveLabels,
        (2*axialMomentumReal n*signedBaseline y)*‖u (outerLabel s n)‖^2 := by
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  simp [Fin.sum_univ_four,retainedPositiveLabels,outerDiagonal,retainedLabel,reflectedRow,outerLabel,add_assoc]

private theorem retainedSquares_sum (S : Finset ℤ) (y : Class43.TransverseCell) (u : ℤ → ℂ)
    (hRows : ∀ (a : Fin 3) (r : Fin 4) (s : Bool), r ≠ 0 →
      (∑ i : RetainedRow, retainedSquareRow a (r,s) y i*u (retainedLabel i)) =
        ∑ n ∈ S, outerSquareRowValue a s y r.val n*u (outerLabel s n)) :
    (∑ a : Fin 3, ∑ out : RetainedRow, retainedSquareWeight a out y*
        ‖∑ i, retainedSquareRow a out y i*u (retainedLabel i)‖^2) =
      ∑ s : Bool, ∑ a : Fin 3, ∑ o ∈ retainedPositiveLabels, outerSquareWeight a o y*
        ‖∑ n ∈ S, outerSquareRowValue a s y o n*u (outerLabel s n)‖^2 := by
  calc
    _ = ∑ a : Fin 3, ∑ r : Fin 4, ∑ s : Bool, retainedSquareWeight a (r,s) y*
        ‖∑ i, retainedSquareRow a (r,s) y i*u (retainedLabel i)‖^2 :=
      Finset.sum_congr rfl (fun _ _ => Fintype.sum_prod_type _)
    _ = ∑ a : Fin 3, ∑ s : Bool, ∑ r : Fin 4, retainedSquareWeight a (r,s) y*
        ‖∑ i, retainedSquareRow a (r,s) y i*u (retainedLabel i)‖^2 :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ s : Bool, ∑ a : Fin 3, ∑ r : Fin 4, retainedSquareWeight a (r,s) y*
        ‖∑ i, retainedSquareRow a (r,s) y i*u (retainedLabel i)‖^2 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro a _
      have hWeight (r : Fin 4) (hr : r ≠ 0) :
          retainedSquareWeight a (r,s) y = outerSquareWeight a r.val y := by
        simp [retainedSquareWeight,hr,outerSquareWeight,axialMomentumReal]
      simp only [Fin.sum_univ_four]
      rw [hRows a 1 s (by decide),hRows a 2 s (by decide),hRows a 3 s (by decide),
        hWeight 1 (by decide),hWeight 2 (by decide),hWeight 3 (by decide)]
      simp [retainedSquareWeight,retainedPositiveLabels,add_assoc]

private theorem outerBaseline_sum_split (S : Finset ℤ) (hS : ∀ n ∈ S, 1 ≤ n)
    (hRet : retainedPositiveLabels ⊆ S) (s : Bool) (y : Class43.TransverseCell) (u : ℤ → ℂ) :
    (∑ n ∈ S, (if n ≤ 3 then 2*axialMomentumReal n*signedBaseline y else
        (1/25)*axialMomentumReal n)*‖u (outerLabel s n)‖^2) =
      (∑ n ∈ retainedPositiveLabels, (2*axialMomentumReal n*signedBaseline y)*‖u (outerLabel s n)‖^2) +
        ∑ n ∈ S, if 4 ≤ n then (1/25)*axialMomentumReal n*‖u (outerLabel s n)‖^2 else 0 := by
  let f (n : ℤ) := if n ∈ retainedPositiveLabels then
    (2*axialMomentumReal n*signedBaseline y)*‖u (outerLabel s n)‖^2 else 0
  have hsum :
      (∑ n ∈ S, f n) =
        ∑ n ∈ retainedPositiveLabels, (2*axialMomentumReal n*signedBaseline y)*‖u (outerLabel s n)‖^2 := by
    rw [← Finset.sum_subset hRet (fun n _ hn => by simp [f,hn])]
    exact Finset.sum_congr rfl (fun n hn => by simp [f,hn])
  rw [← hsum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases h : n ≤ 3
  · have hnR : n ∈ retainedPositiveLabels := by
      have hp := hS n hn
      simp [retainedPositiveLabels]
      omega
    simp [h,f,hnR,show ¬ 4 ≤ n by omega]
  · have h4 : 4 ≤ n := by omega
    have hnR : n ∉ retainedPositiveLabels := by simp [retainedPositiveLabels]; omega
    simp [h,f,hnR,h4]

private theorem diagonal_abs_outerLabel (s : Bool) (n : ℤ) (hn : 0 ≤ n) :
    |axialMomentumReal (outerLabel s n)| = axialMomentumReal n := by
  have hn' : 0 ≤ (n : ℝ) := by exact_mod_cast hn
  have hp : 0 ≤ axialMomentumReal n := by unfold axialMomentumReal; linarith
  cases s
  · exact abs_of_nonneg hp
  · have he : axialMomentumReal (outerLabel true n) = -axialMomentumReal n := by
      simp [outerLabel,axialMomentumReal]
      ring
    rw [he,abs_neg,abs_of_nonneg hp]

private theorem finiteReflectedTail_eq (S : Finset ℤ) (hS : ∀ n ∈ S, 1 ≤ n) (u : ℤ → ℂ) :
    (∑ n ∈ finiteReflectedAxialRows S, if n < -4 ∨ 4 ≤ n then
      (1/25 : ℝ) * |axialMomentumReal n| * ‖u n‖^2 else 0) =
      ∑ s : Bool, ∑ n ∈ S, if 4 ≤ n then (1/25 : ℝ)*axialMomentumReal n*
        ‖u (outerLabel s n)‖^2 else 0 := by
  rw [sum_finiteReflectedAxialRows S hS]
  have h₀ : (0:ℤ) ∉ S := by intro h; have := hS 0 h; omega
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_insert h₀]
  have hz : ¬ (outerLabel s 0 < -4 ∨ 4 ≤ outerLabel s 0) := by
    cases s <;> norm_num [outerLabel]
  rw [ite_eq_right hz,zero_add]
  apply Finset.sum_congr rfl
  intro n hn
  have hNonneg : 0 ≤ n := by have := hS n hn; omega
  have he : (outerLabel s n < -4 ∨ 4 ≤ outerLabel s n) ↔ 4 ≤ n := by
    cases s <;> simp only [outerLabel,ite_true,Bool.false_eq_true,ite_false] <;> omega
  simp only [he,diagonal_abs_outerLabel s n hNonneg]

/-- Pointwise finite axial comparison, before integration in the transverse
variable. The row identity specifies the exact retained square outputs. -/
theorem finiteReflectedSigned_ge_retained_and_tail (S : Finset ℤ) (hS : ∀ n ∈ S, 1 ≤ n)
    (hRet : retainedPositiveLabels ⊆ S) (y : Class43.TransverseCell) (u : ℤ → ℂ)
    (hRows : ∀ (a : Fin 3) (r : Fin 4) (s : Bool), r ≠ 0 →
      (∑ i : RetainedRow, retainedSquareRow a (r,s) y i*u (retainedLabel i)) =
        ∑ n ∈ S, outerSquareRowValue a s y r.val n*u (outerLabel s n)) :
    let v := fun i : RetainedRow => u (retainedLabel i)
    (star v ⬝ᵥ (retainedSignedMatrix y *ᵥ v)).re +
      (∑ n ∈ finiteReflectedAxialRows S, if n < -4 ∨ 4 ≤ n then
        (1/25 : ℝ) * |axialMomentumReal n| * ‖u n‖^2 else 0) ≤
      (∑ r ∈ finiteReflectedAxialRows S, ∑ m ∈ finiteReflectedAxialRows S,
        conj (u r)*fullSignedAxialEntry y r m*u m).re := by
  dsimp only
  rw [retainedSignedMatrix_qf_parts,finiteReflectedSignedQuadratic_split S hS hRet,
    Complex.add_re,Complex.re_sum,outerDiagonal_sum,retainedSquares_sum S y u hRows,
    finiteReflectedTail_eq S hS]
  have hOuter := Finset.sum_le_sum (s := (Finset.univ : Finset Bool))
    (fun s _ => signedOuterBlock_ge_retained_and_tail s y S hS (fun n => u (outerLabel s n)))
  simp only [outerBaseline_sum_split S hS hRet,Finset.sum_add_distrib] at hOuter
  unfold fullSignedAxialEntry
  unfold retainedPositiveLabels at hOuter ⊢
  linarith only [hOuter]

end PeriodicAcoustic.Class59
