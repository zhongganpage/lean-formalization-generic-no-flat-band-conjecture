import PeriodicAcoustic.Class65UnroundedHighMajorant

/-! A whole-lattice row of the high commutator can be bounded by its
individual Laurent contributions before combining equal keys. This is
useful in the tails, where the crossings all have decreasing magnitude. -/

noncomputable section

open scoped BigOperators

namespace PeriodicAcoustic.Class65.DetuningRegime

open Class62

def slotLayerAt (i : DetuningRow) (s : HighLaurentSlot) : ℤ :=
  i.2 - (highLaurentSlotKey s 0).1.2

def slotKeyAt (i : DetuningRow) (s : HighLaurentSlot) : HorizontalLaurentKey :=
  highLaurentSlotKey s (slotLayerAt i s)

theorem slotKeyAt_outputVert (i : DetuningRow) (s : HighLaurentSlot) :
    (slotKeyAt i s).1.2 = i.2 := by
  unfold slotKeyAt
  rw [highLaurentSlotKey_outputVert]
  unfold slotLayerAt
  omega

def highSlotRowContribution (p : DetuningRegime) (x : DetuningRow → ℝ)
    (i : DetuningRow) (s : HighLaurentSlot) : ℝ :=
  if (slotKeyAt i s).1 = i then
    ‖GaussianRat.toComplex (p.highLaurentSlotCoefficient s (slotLayerAt i s))‖ *
      x (slotKeyAt i s).2.1
  else 0

private theorem highWeight_zero_outside_row (p : DetuningRegime) (i j : DetuningRow)
    (h : ¬ ((-5 ≤ j.1 ∧ j.1 ≤ 4) ∧ j.2 ∈ Finset.Icc (i.2-2) (i.2+2))) :
    p.highWeight i j = 0 := by
  unfold highWeight
  apply Finset.sum_eq_zero
  intro k _
  rw [p.fullHighLaurentCoefficient_eq_zero_outside]
  · simp
  · intro hk
    refine h ⟨hk.2.1, Finset.mem_Icc.mpr ?_⟩
    have hv := hk.2.2.1
    change (i.2-j.2).natAbs ≤ 2 at hv
    omega

theorem highWeight_row_le_slotNorm (p : DetuningRegime) (x : DetuningRow → ℝ)
    (hx : ∀ i, 0 ≤ x i) (i : DetuningRow) :
    (∑' j, p.highWeight i j*x j) ≤ ∑ s, p.highSlotRowContribution x i s := by
  let S := (Finset.Icc (-5 : ℤ) 4).product (Finset.Icc (i.2-2) (i.2+2))
  let H := Finset.Icc (-2 : ℤ) 2
  have hS (j : DetuningRow) (hj : j ∉ S) : p.highWeight i j*x j = 0 := by
    rw [p.highWeight_zero_outside_row i j (fun h =>
      hj (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr h.1, h.2⟩)), zero_mul]
  rw [tsum_eq_sum hS]
  have hRange : (Finset.univ : Finset (Fin 5)).image (fun h => (h.val : ℤ)-2) = H := by
    decide +kernel
  have hHi (j : DetuningRow) :
      p.highWeight i j*x j =
        ∑ h ∈ H, ‖GaussianRat.toComplex (p.fullHighLaurentCoefficient (i,j,h))‖*x j := by
    unfold highWeight
    rw [Finset.sum_mul, ← hRange, Finset.sum_image]
    intro a _ b _ h
    apply Fin.ext
    change (a.val : ℤ)-2 = (b.val : ℤ)-2 at h
    omega
  simp_rw [hHi]
  calc
    _ ≤ ∑ j ∈ S, ∑ h ∈ H, ∑ s : HighLaurentSlot,
        if slotKeyAt i s = (i,j,h) then
          ‖GaussianRat.toComplex (p.highLaurentSlotCoefficient s (slotLayerAt i s))‖*x j
        else 0 := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro h _
      unfold fullHighLaurentCoefficient combinedVerticalCoefficient
      rw [map_sum]
      apply (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (hx j)).trans_eq
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s _
      dsimp only
      by_cases he : slotKeyAt i s = (i,j,h)
      · have he' : highLaurentSlotKey s (i.2-(highLaurentSlotKey s 0).1.2) = (i,j,h) := he
        simp only [ite_eq_left he,ite_eq_left he']
        rfl
      · have he' : highLaurentSlotKey s (i.2-(highLaurentSlotKey s 0).1.2) ≠ (i,j,h) := he
        simp only [ite_eq_right he,ite_eq_right he',map_zero,norm_zero,zero_mul]
    _ = ∑ s, p.highSlotRowContribution x i s := by
      let T (j : DetuningRow) (h : ℤ) (s : HighLaurentSlot) : ℝ :=
        if slotKeyAt i s = (i,j,h) then
          ‖GaussianRat.toComplex (p.highLaurentSlotCoefficient s (slotLayerAt i s))‖*x j
        else 0
      change (∑ j ∈ S, ∑ h ∈ H, ∑ s, T j h s) = _
      have hSwap (j : DetuningRow) :
          (∑ h ∈ H, ∑ s, T j h s) = ∑ s, ∑ h ∈ H, T j h s :=
        Finset.sum_comm
      simp_rw [hSwap]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_comm]
      let k := slotKeyAt i s
      change (∑ h ∈ H, ∑ j ∈ S, if k = (i,j,h) then
        ‖GaussianRat.toComplex (p.highLaurentSlotCoefficient s (slotLayerAt i s))‖*x j else 0) = _
      by_cases he : k.1 = i
      · have hk := highLaurentSlotKey_support s (slotLayerAt i s)
        change (-5 ≤ k.1.1 ∧ k.1.1 ≤ 4) ∧ (-5 ≤ k.2.1.1 ∧ k.2.1.1 ≤ 4) ∧
          (k.1.2-k.2.1.2).natAbs ≤ 2 ∧ k.2.2.natAbs ≤ 2 at hk
        have hj : k.2.1 ∈ S := by
          refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hk.2.1, Finset.mem_Icc.mpr ?_⟩
          have hv := hk.2.2.1
          rw [he] at hv
          omega
        have hh : k.2.2 ∈ H := Finset.mem_Icc.mpr (by have hh := hk.2.2.2; omega)
        unfold highSlotRowContribution
        rw [ite_eq_left he, Finset.sum_eq_single_of_mem k.2.2 hh]
        · rw [Finset.sum_eq_single_of_mem k.2.1 hj]
          · rw [ite_eq_left (show k = (i,k.2.1,k.2.2) from Prod.ext he (Prod.ext rfl rfl))]
          · intro j _ hne
            exact ite_eq_right (fun hk' => hne ((congrArg (fun t : HorizontalLaurentKey => t.2.1) hk').symm))
        · intro h _ hne
          apply Finset.sum_eq_zero
          intro j _
          exact ite_eq_right (fun hk' => hne ((congrArg (fun t : HorizontalLaurentKey => t.2.2) hk').symm))
      · unfold highSlotRowContribution
        rw [ite_eq_right he]
        apply Finset.sum_eq_zero
        intro h _
        apply Finset.sum_eq_zero
        intro j _
        exact ite_eq_right (fun h' => he (congrArg Prod.fst h'))

end PeriodicAcoustic.Class65.DetuningRegime
