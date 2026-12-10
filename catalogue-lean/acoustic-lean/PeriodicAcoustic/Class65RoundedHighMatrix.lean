import PeriodicAcoustic.Class65HighLaurentSymmetry
import PeriodicAcoustic.Class65GlobalSignedError

/-! The exact rounded high comparison has symmetric coefficients and
finite axial, horizontal, and vertical bandwidth. -/

noncomputable section

open scoped BigOperators

namespace PeriodicAcoustic.Class65

open Class59 Class62

private theorem axialHopLabel_horizontal_le (a : AxialHop) : (axialHopLabel a 1).natAbs ≤ 2 := by
  fin_cases a <;> decide +kernel

theorem highLaurentSlotKey_support (slot : HighLaurentSlot) (r : ℤ) :
    let k := highLaurentSlotKey slot r
    (-5 ≤ k.1.1 ∧ k.1.1 ≤ 4) ∧
      (-5 ≤ k.2.1.1 ∧ k.2.1.1 ≤ 4) ∧
      (k.1.2-k.2.1.2).natAbs ≤ 2 ∧ k.2.2.natAbs ≤ 2 := by
  obtain ⟨n,s,b,a⟩ := slot
  have ha := axialHopLabel_axial_le a
  have hb := axialHopLabel_vertical_le a
  have hh := axialHopLabel_horizontal_le a
  have hn := n.isLt
  cases s <;> cases b <;>
    simp only [highLaurentSlotKey, slotEndpoints, hopInputRow, Bool.false_eq_true, ite_false, ite_true,
      Int.natAbs_neg] <;> omega

namespace DetuningRegime

theorem fullHighLaurentCoefficient_eq_zero_outside (p : DetuningRegime) (k : HorizontalLaurentKey)
    (h : ¬ ((-5 ≤ k.1.1 ∧ k.1.1 ≤ 4) ∧ (-5 ≤ k.2.1.1 ∧ k.2.1.1 ≤ 4) ∧
      (k.1.2-k.2.1.2).natAbs ≤ 2 ∧ k.2.2.natAbs ≤ 2)) :
    p.fullHighLaurentCoefficient k = 0 := by
  unfold fullHighLaurentCoefficient combinedVerticalCoefficient
  apply Finset.sum_eq_zero
  intro slot _
  dsimp only
  split
  · rename_i he
    exact (h (he ▸ highLaurentSlotKey_support slot _)).elim
  · rfl

theorem sharpenedRoundedModulus_zero : sharpenedRoundedModulus 0 = 0 := by
  decide +kernel

def roundedHighWeight (p : DetuningRegime) (i j : DetuningRow) : ℝ :=
  ∑ h : Fin 5, (sharpenedRoundedModulus
    (p.fullHighLaurentCoefficient (i,j,(h.val : ℤ)-2)) : ℝ)/100000000

theorem roundedHighWeight_nonneg (p : DetuningRegime) (i j : DetuningRow) :
    0 ≤ p.roundedHighWeight i j := by
  unfold roundedHighWeight
  exact Finset.sum_nonneg (fun _ _ => by positivity)

theorem roundedHighWeight_symmetric (p : DetuningRegime) (i j : DetuningRow) :
    p.roundedHighWeight i j = p.roundedHighWeight j i := by
  unfold roundedHighWeight
  conv_rhs => rw [← Equiv.sum_comp (Fin.revPerm : Fin 5 ≃ Fin 5)]
  apply Finset.sum_congr rfl
  intro h _
  have he : ((Fin.rev h).val : ℤ)-2 = -((h.val : ℤ)-2) := by
    simp only [Fin.val_rev]
    omega
  change _ = (sharpenedRoundedModulus (p.fullHighLaurentCoefficient (j,i,((Fin.rev h).val : ℤ)-2)) : ℝ)/100000000
  rw [he, ← show adjointLaurentKey (i,j,(h.val : ℤ)-2) = (j,i,-((h.val : ℤ)-2)) from rfl,
    p.roundedHighCoefficient_adjoint]

theorem roundedHighWeight_eq_zero_of_wide (p : DetuningRegime) (i j : DetuningRow)
    (h : 2 < (i.2-j.2).natAbs) : p.roundedHighWeight i j = 0 := by
  unfold roundedHighWeight
  apply Finset.sum_eq_zero
  intro b _
  rw [p.fullHighLaurentCoefficient_eq_zero_outside _ (fun hk => (not_le_of_gt h) hk.2.2.1),
    sharpenedRoundedModulus_zero]
  norm_num

/-- The rounded high row is finite, including when no finite energy
cutoff is imposed on the lattice. -/
theorem roundedHighWeight_finite_row (p : DetuningRegime) (i : DetuningRow) :
    Function.HasFiniteSupport (p.roundedHighWeight i) := by
  let S := (Finset.Icc (-5 : ℤ) 4).product (Finset.Icc (i.2-2) (i.2+2))
  apply (S.finite_toSet).subset
  intro j hj
  change p.roundedHighWeight i j ≠ 0 at hj
  by_contra hn
  apply hj
  by_cases hV : (i.2-j.2).natAbs ≤ 2
  · have hV' : j.2 ∈ Finset.Icc (i.2-2) (i.2+2) := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    have hJ : ¬ (-5 ≤ j.1 ∧ j.1 ≤ 4) := fun h => hn (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr h,hV'⟩)
    unfold roundedHighWeight
    apply Finset.sum_eq_zero
    intro b _
    rw [p.fullHighLaurentCoefficient_eq_zero_outside _ (fun hk => hJ hk.2.1),
      sharpenedRoundedModulus_zero]
    norm_num
  · exact p.roundedHighWeight_eq_zero_of_wide i j (lt_of_not_ge hV)

/-- The sum of the rounded Laurent placements for one fixed input/output
pair is exactly the nonnegative high matrix entry times the two magnitudes. -/
theorem tsum_roundedLaurentErrorTerm_eq_highWeight (p : DetuningRegime) (f : CellL2)
    (i j : DetuningRow) :
    (∑' h : ℤ, p.roundedLaurentErrorTerm f (i,j,h)) =
      p.roundedHighWeight i j*‖horizontalRowAt f i‖*‖horizontalRowAt f j‖ := by
  rw [tsum_eq_sum (s := Finset.Icc (-2 : ℤ) 2)]
  · unfold roundedHighWeight roundedLaurentErrorTerm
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
    unfold roundedLaurentErrorTerm
    rw [p.fullHighLaurentCoefficient_eq_zero_outside _ (fun hk => h' hk.2.2.2),
      sharpenedRoundedModulus_zero]
    simp

end DetuningRegime
end PeriodicAcoustic.Class65
