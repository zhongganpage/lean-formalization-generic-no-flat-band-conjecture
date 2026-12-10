import PeriodicAcoustic.AffineCollisionContinuation
import PeriodicAcoustic.FiniteCoefficientArrays

/-! Generic no-flat-band theorem on finite-dimensional families with a
constant positive shared anchor. Applied to a mean-zero Fourier basis, this
is the fixed-mean assertion of Class 13. -/

noncomputable section

open Set MeasureTheory
open scoped BigOperators

namespace PeriodicAcoustic

private theorem exists_entry_bound_of_continuous (B : Field)
    (hB : ∀ i j, Continuous (fun x => B x i j)) : ∃ b ≥ 0, ∀ x i j, |B x i j| ≤ b := by
  have hb (i j : Fin 3) := (isCompact_range (hB i j).abs).bddAbove
  choose N hN using hb
  let b := ∑ i, ∑ j, max (N i j) 0
  have hpos (i j : Fin 3) : 0 ≤ max (N i j) 0 := le_max_right ..
  refine ⟨b, Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hpos i j)), fun x i j => ?_⟩
  exact (hN i j ⟨x,rfl⟩).trans ((le_max_left _ _).trans
    ((Finset.single_le_sum (fun j _ => hpos i j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun i _ => Finset.sum_nonneg (fun j _ => hpos i j)) (Finset.mem_univ i))))

/-- A prescribed finite real coefficient array with an arbitrary constant
positive anchor is generically free of flat energies on its admissible
region. The bad set has zero Lebesgue measure, and the good set is dense Gδ. -/
theorem finiteCoefficientArrays_generic_noFlat {ι : Type*} [Fintype ι]
    (C : Fin 3 → Fin 3 → ℝ) (hC : ∀ i j, C i j = C j i) {a : ℝ} (ha : 0 < a)
    (hell : RealElliptic (constantTensor C hC).field a) (B : ι → Field)
    (hB : ∀ l i j, Continuous (fun x => B l x i j)) (hBs : ∀ l x i j, B l x i j = B l x j i) :
    let A := coefficientField (constantTensor C hC).field B
    let U := admissibleCoefficientSet (constantTensor C hC).field B
    volume {v ∈ U | ¬ NoFlatOn (A v) univ} = 0 ∧
      IsGδ {v : U | NoFlatOn (A v.1) univ} ∧ Dense {v : U | NoFlatOn (A v.1) univ} := by
  let C₀ := (constantTensor C hC).field
  let A := coefficientField C₀ B
  let U := admissibleCoefficientSet C₀ B
  have hC₀sym : ∀ x i j, C₀ x i j = C₀ x j i := by
    intro x i j
    simpa only [C₀, constantTensor_field] using hC i j
  have hC₀ : BoundedField C₀ := continuous_boundedField (fun i j => by
    simpa only [C₀, constantTensor_field] using (continuous_const : Continuous (fun _ : Cell => C i j)))
  have hcB (l : ι) : BoundedField (B l) := continuous_boundedField (hB l)
  have hU : IsOpen U := admissibleCoefficientSet_isOpen C₀ B hB
  have h₀ : a ≤ C 0 0 := by
    have h := hell (0 : Cell) (fun i => if i = 0 then (1 : ℝ) else 0)
    simpa [Fin.sum_univ_three, constantTensor_field] using h
  obtain ⟨t, _, hsep⟩ := constantTensor_exists_separated C hC (ha.trans_le h₀)
    (0 : Phase) 0 univ isOpen_univ univ_nonempty
  apply finiteArrays_generic_noFlat_of_anchored_counts A (coefficientField_bounded C₀ B hC₀ hcB) hU
    (fun i j => (continuous_coefficientField_entry C₀ B hC₀ hcB i j).comp continuous_subtype_val)
    (fun _ hv => hv)
  intro v hv
  obtain ⟨b, hb, hvt⟩ := hv
  let D := coefficientDirection B v
  have hDcont (i j : Fin 3) : Continuous (fun x => D x i j) :=
    continuous_finsetSum _ (fun l _ => continuous_const.mul (hB l i j))
  obtain ⟨d, hd, hsup⟩ := exists_entry_bound_of_continuous D hDcont
  have hsym (s : ℝ) (x : Cell) (i j : Fin 3) : affineField C₀ D s x i j = affineField C₀ D s x j i := by
    rw [← coefficientField_radial C₀ B v s]
    exact coefficientField_symmetric C₀ B hC₀sym hBs _ x i j
  have hcount := affineCollisionParameters_countable_of_separated_start C₀ D hC₀
    (coefficientDirection_bounded B hcB v) 0 (Function.update 0 0 t) hsym (lt_min ha hb)
    (coefficientField_segment_elliptic C₀ B v a b hell hvt) (mul_nonneg (by norm_num) hd)
    (quadratic_abs_le_of_entry_bound D d hd hsup) hsep
  apply hcount.mono
  rintro s ⟨hs, _, hbad⟩
  refine ⟨hs, fun hsep' => hbad ?_⟩
  change NoFlatOn (coefficientField C₀ B (s • v)) univ
  rw [coefficientField_radial C₀ B v s]
  exact hsep'.noFlatOn

end PeriodicAcoustic
