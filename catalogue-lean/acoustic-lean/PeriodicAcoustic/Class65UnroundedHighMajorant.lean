import PeriodicAcoustic.Class65RoundedHighMatrix
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! The symmetric unrounded high kernel is bounded by upward rounding
in the interior and permits a cancellation-free exterior comparison. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class65.DetuningRegime

open Class62

def highWeight (p : DetuningRegime) (i j : DetuningRow) : ℝ :=
  ∑ h : Fin 5, ‖GaussianRat.toComplex (p.fullHighLaurentCoefficient (i,j,(h.val : ℤ)-2))‖

theorem highWeight_nonneg (p : DetuningRegime) (i j : DetuningRow) : 0 ≤ p.highWeight i j :=
  Finset.sum_nonneg (fun _ _ => norm_nonneg _)

theorem highWeight_le_rounded (p : DetuningRegime) (i j : DetuningRow) :
    p.highWeight i j ≤ p.roundedHighWeight i j :=
  Finset.sum_le_sum (fun _ _ => sharpenedRoundedModulus_dominates _)

theorem highWeight_symmetric (p : DetuningRegime) (i j : DetuningRow) :
    p.highWeight i j = p.highWeight j i := by
  unfold highWeight
  conv_rhs => rw [← Equiv.sum_comp (Fin.revPerm : Fin 5 ≃ Fin 5)]
  apply Finset.sum_congr rfl
  intro h _
  have he : ((Fin.rev h).val : ℤ)-2 = -((h.val : ℤ)-2) := by
    simp only [Fin.val_rev]
    omega
  change _ = ‖GaussianRat.toComplex (p.fullHighLaurentCoefficient (j,i,((Fin.rev h).val : ℤ)-2))‖
  rw [he, ← show adjointLaurentKey (i,j,(h.val : ℤ)-2) = (j,i,-((h.val : ℤ)-2)) from rfl,
    p.fullHighLaurentCoefficient_adjoint, GaussianRat.toComplex_star, Complex.norm_conj]

theorem highWeight_finite_row (p : DetuningRegime) (i : DetuningRow) :
    Function.HasFiniteSupport (p.highWeight i) := by
  apply (p.roundedHighWeight_finite_row i).subset
  intro j hj
  change p.highWeight i j ≠ 0 at hj
  change p.roundedHighWeight i j ≠ 0
  exact fun hz => hj (le_antisymm ((p.highWeight_le_rounded i j).trans_eq hz) (p.highWeight_nonneg i j))

def highErrorTerm (p : DetuningRegime) (f : CellL2) (k : HorizontalLaurentKey) : ℝ :=
  ‖GaussianRat.toComplex (p.fullHighLaurentCoefficient k)‖*
    ‖horizontalRowAt f k.1‖*‖horizontalRowAt f k.2.1‖

theorem highErrorTerm_horizontal_support (p : DetuningRegime) (f : CellL2) (i j : DetuningRow) :
    Function.HasFiniteSupport (fun h : ℤ => p.highErrorTerm f (i,j,h)) := by
  let S := Finset.Icc (-2 : ℤ) 2
  apply S.finite_toSet.subset
  intro h hh
  by_contra hn
  have h' : ¬ h.natAbs ≤ 2 := by change h ∉ S at hn; simp only [S, Finset.mem_Icc] at hn; omega
  apply hh
  change p.highErrorTerm f (i,j,h) = 0
  unfold highErrorTerm
  rw [p.fullHighLaurentCoefficient_eq_zero_outside _ (fun hk => h' hk.2.2.2)]
  simp

theorem tsum_highErrorTerm_eq_highWeight (p : DetuningRegime) (f : CellL2) (i j : DetuningRow) :
    (∑' h : ℤ, p.highErrorTerm f (i,j,h)) =
      p.highWeight i j*‖horizontalRowAt f i‖*‖horizontalRowAt f j‖ := by
  rw [tsum_eq_sum (s := Finset.Icc (-2 : ℤ) 2)]
  · unfold highWeight highErrorTerm
    simp only [Finset.sum_mul]
    have hRange : (Finset.univ : Finset (Fin 5)).image (fun h => (h.val : ℤ)-2) =
        Finset.Icc (-2 : ℤ) 2 := by decide +kernel
    rw [← hRange, Finset.sum_image]
    intro a _ b _ h
    apply Fin.ext
    change (a.val : ℤ)-2 = (b.val : ℤ)-2 at h
    omega
  · intro h hh
    have h' : ¬ h.natAbs ≤ 2 := by
      simp only [Finset.mem_Icc] at hh
      omega
    unfold highErrorTerm
    rw [p.fullHighLaurentCoefficient_eq_zero_outside _ (fun hk => h' hk.2.2.2)]
    simp

theorem tsum_highErrorTerm_eq_pairWeight (p : DetuningRegime) (f : CellL2)
    (h : Summable (fun ij : DetuningRow × DetuningRow =>
      p.highWeight ij.1 ij.2*‖horizontalRowAt f ij.1‖*‖horizontalRowAt f ij.2‖)) :
    Summable (p.highErrorTerm f) ∧
      (∑' k, p.highErrorTerm f k) =
        ∑' ij : DetuningRow × DetuningRow, p.highWeight ij.1 ij.2*
          ‖horizontalRowAt f ij.1‖*‖horizontalRowAt f ij.2‖ := by
  let e : (DetuningRow × DetuningRow) × ℤ ≃ HorizontalLaurentKey :=
    Equiv.prodAssoc DetuningRow DetuningRow ℤ
  let G : (DetuningRow × DetuningRow) × ℤ → ℝ := p.highErrorTerm f ∘ e
  have hG : Summable G := by
    refine (summable_prod_of_nonneg (fun k => by
      unfold G highErrorTerm; dsimp only [Function.comp_apply]; positivity)).mpr ⟨?_,?_⟩
    · intro ij
      exact summable_of_hasFiniteSupport (p.highErrorTerm_horizontal_support f ij.1 ij.2)
    · change Summable (fun ij : DetuningRow × DetuningRow => ∑' k : ℤ, p.highErrorTerm f (ij.1,ij.2,k))
      simp_rw [p.tsum_highErrorTerm_eq_highWeight]
      exact h
  refine ⟨e.summable_iff.mp hG, ?_⟩
  rw [← e.tsum_eq (p.highErrorTerm f)]
  change (∑' a, G a) = _
  rw [hG.tsum_prod]
  apply tsum_congr
  intro ij
  exact p.tsum_highErrorTerm_eq_highWeight f ij.1 ij.2

/-- The exact high signed error is dominated by its symmetric global
unrounded weight, whenever its quadratic majorant is summable. -/
theorem abs_fullHighLaurentPairing_le_highWeight (p : DetuningRegime) (f : CellL2)
    (h : Summable (fun ij : DetuningRow × DetuningRow =>
      p.highWeight ij.1 ij.2*‖horizontalRowAt f ij.1‖*‖horizontalRowAt f ij.2‖)) :
    |(∑' k, GaussianRat.toComplex (p.fullHighLaurentCoefficient k)*horizontalLaurentUnitPairing f k).re| ≤
      ∑' ij : DetuningRow × DetuningRow, p.highWeight ij.1 ij.2*
        ‖horizontalRowAt f ij.1‖*‖horizontalRowAt f ij.2‖ := by
  obtain ⟨hS,hEq⟩ := p.tsum_highErrorTerm_eq_pairWeight f h
  have hLe (k : HorizontalLaurentKey) :
      ‖GaussianRat.toComplex (p.fullHighLaurentCoefficient k)*horizontalLaurentUnitPairing f k‖ ≤
        p.highErrorTerm f k := by
    unfold highErrorTerm
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_horizontalLaurentUnitPairing_le f k) (norm_nonneg _)
  have hF := hS.of_nonneg_of_le (fun k => norm_nonneg
    (GaussianRat.toComplex (p.fullHighLaurentCoefficient k)*horizontalLaurentUnitPairing f k)) hLe
  exact (Complex.abs_re_le_norm _).trans ((norm_tsum_le_tsum_norm hF).trans
    ((hF.tsum_le_tsum hLe hS).trans_eq hEq))

end PeriodicAcoustic.Class65.DetuningRegime
