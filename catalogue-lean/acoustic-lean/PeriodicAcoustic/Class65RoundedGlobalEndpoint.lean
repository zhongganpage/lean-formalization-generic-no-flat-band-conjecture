import PeriodicAcoustic.Class65SignedTraceRows
import PeriodicAcoustic.Class62InfiniteWeightedRows

/-! Transfer the global weighted row-sum inequality to the actual
Class 65 physical trace. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class65

open Class59 (outerLabel TransversePhase)

abbrev TraceRow := (Bool × Fin 5) × ℤ

def traceRowLabel (i : TraceRow) : ℤ × ℤ :=
  (outerLabel i.1.1 i.1.2.val, i.2)

theorem traceRowLabel_injective : Function.Injective traceRowLabel := by
  rintro ⟨⟨s,j⟩,r⟩ ⟨⟨t,k⟩,v⟩ h
  have hx := congrArg Prod.fst h
  have hz := congrArg Prod.snd h
  change outerLabel s (j.val : ℤ) = outerLabel t (k.val : ℤ) at hx
  change r = v at hz
  subst v
  cases s <;> cases t <;> simp [outerLabel] at hx ⊢ <;> omega

def traceRowMagnitude (f : CellL2) (i : TraceRow) : ℝ :=
  ‖horizontalFourierRow f (traceRowLabel i).1 (traceRowLabel i).2‖

namespace DetuningRegime

def traceRowWeight (p : DetuningRegime) (i : TraceRow) : ℝ := p.diagonal i.1.2

theorem traceRowWeight_pos (p : DetuningRegime) (i : TraceRow) : 0 < p.traceRowWeight i :=
  p.diagonal_pos i.1.2

private theorem traceRowWeight_le_two (p : DetuningRegime) (i : TraceRow) :
    p.traceRowWeight i ≤ 2 := by
  change (p.diagonalMilli i.1.2 : ℝ)/1000 ≤ 2
  have h (p : DetuningRegime) (j : Fin 5) : p.diagonalMilli j ≤ 2000 := by
    cases p <;> fin_cases j <;> decide +kernel
  have h' : (p.diagonalMilli i.1.2 : ℝ) ≤ 2000 := by exact_mod_cast h p i.1.2
  linarith only [h']

theorem summable_traceRowMass (p : DetuningRegime) (f : CellL2) :
    Summable (fun i : TraceRow => p.traceRowWeight i*(traceRowMagnitude f i)^2) := by
  have h := (hasSum_horizontalFourierRow_norm_sq f).summable.comp_injective traceRowLabel_injective
  change Summable (fun i : TraceRow => (traceRowMagnitude f i)^2) at h
  exact (h.mul_left (2 : ℝ)).of_nonneg_of_le
    (fun i => mul_nonneg (p.traceRowWeight_pos i).le (sq_nonneg _))
    (fun i => mul_le_mul_of_nonneg_right (p.traceRowWeight_le_two i) (sq_nonneg _))

theorem physicalTraceDiagonal_eq_tsum (p : DetuningRegime) (f : CellL2) :
    p.physicalTraceDiagonal f = ∑' i : TraceRow, p.traceRowWeight i*(traceRowMagnitude f i)^2 := by
  rw [p.physicalTraceDiagonal_eq_horizontal, (p.summable_traceRowMass f).tsum_prod, tsum_fintype,
    Fintype.sum_prod_type]
  simp only [traceRowWeight, traceRowMagnitude, traceRowLabel, tsum_mul_left]

/-- A strict row-sum estimate for any certified physical error majorant
excludes a normalized kernel at the corresponding detuned phase. -/
theorem normalizedPencil_injective_of_rounded_majorant (p : DetuningRegime)
    (e : ℝ) (β : TransversePhase) (ρ : ℝ) (hρ : ρ < 1)
    (R : TraceRow → TraceRow → ℝ) (x : TraceRow → ℝ)
    (hR : ∀ i j, 0 ≤ R i j) (hSym : ∀ i j, R i j = R j i) (hx : ∀ i, 0 < x i)
    (hrowSum : ∀ i, Summable fun j => R i j*x j)
    (hrow : ∀ i, (∑' j, R i j*x j) ≤ ρ*p.traceRowWeight i*x i)
    (hError : ∀ u : formGraph 0, p.normalizedPencil e β u = 0 →
      let f := formGraphValue 0 u;
      -p.physicalRemovedCenter u ≤
        (∑' a : TraceRow × TraceRow, R a.1 a.2*traceRowMagnitude f a.1*traceRowMagnitude f a.2)) :
    Function.Injective (p.normalizedPencil e β) := by
  have hG (i : TraceRow) : 0 ≤ ρ*p.traceRowWeight i := by
    have hi := (tsum_nonneg (fun j => mul_nonneg (hR i j) (hx j).le)).trans (hrow i)
    exact le_of_not_gt (fun hj => (not_lt_of_ge hi) (mul_neg_of_neg_of_pos hj (hx i)))
  have hZero (u : formGraph 0) (hu : p.normalizedPencil e β u = 0) : u = 0 := by
    let f := formGraphValue 0 u
    obtain ⟨_,hQ⟩ := Class62.summable_weighted_row_quadratic R x (traceRowMagnitude f)
      p.traceRowWeight ρ hR hSym hx (fun i => norm_nonneg _) hG hrowSum hrow (p.summable_traceRowMass f)
    rw [← p.physicalTraceDiagonal_eq_tsum f] at hQ
    exact p.kernel_eq_zero_of_removedCenter_ratio e β u hu hρ ((hError u hu).trans hQ)
  intro u v h
  exact sub_eq_zero.mp (hZero (u-v) (by rw [map_sub,h,sub_self]))

end DetuningRegime
end PeriodicAcoustic.Class65
