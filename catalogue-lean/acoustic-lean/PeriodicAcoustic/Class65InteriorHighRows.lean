import PeriodicAcoustic.Class65HighSlotRowBound

/-! The rounded high row action is natural-valued and uses only emitted
keys, with all repeated Gaussian coefficients already combined. -/

open scoped BigOperators

namespace PeriodicAcoustic.Class65.DetuningRegime

open Class62

def highRowKeys (i : DetuningRow) : Finset HorizontalLaurentKey :=
  ((Finset.univ : Finset HighLaurentSlot).image (slotKeyAt i)).filter (fun k => k.1 = i)

def fullHighLaurentCoefficientCode (p : DetuningRegime) (k : HorizontalLaurentKey) : GaussianRat :=
  ∑ s : HighLaurentSlot,
    if slotKeyAt k.1 s = k then p.highLaurentSlotCoefficient s (slotLayerAt k.1 s) else 0

theorem fullHighLaurentCoefficientCode_eq (p : DetuningRegime) (k : HorizontalLaurentKey) :
    p.fullHighLaurentCoefficientCode k = p.fullHighLaurentCoefficient k := by
  unfold fullHighLaurentCoefficientCode fullHighLaurentCoefficient combinedVerticalCoefficient
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : slotKeyAt k.1 s = k
  · have h' : highLaurentSlotKey s (k.1.2-(highLaurentSlotKey s 0).1.2) = k := h
    dsimp only
    simp only [ite_eq_left h,ite_eq_left h']
    rfl
  · have h' : highLaurentSlotKey s (k.1.2-(highLaurentSlotKey s 0).1.2) ≠ k := h
    dsimp only
    simp only [ite_eq_right h,ite_eq_right h']

def highRowResponseNat (p : DetuningRegime) (x : DetuningRow → ℕ) (i : DetuningRow) : ℕ :=
  ∑ k ∈ highRowKeys i, sharpenedRoundedModulus (p.fullHighLaurentCoefficientCode k)*x k.2.1

private theorem highCoeff_eq_zero_off_keys (p : DetuningRegime) (i j : DetuningRow) (h : ℤ)
    (hk : (i,j,h) ∉ highRowKeys i) : p.fullHighLaurentCoefficient (i,j,h) = 0 := by
  unfold fullHighLaurentCoefficient combinedVerticalCoefficient
  apply Finset.sum_eq_zero
  intro s _
  dsimp only
  split
  · rename_i he
    exact (hk (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨s,Finset.mem_univ _,he⟩,rfl⟩)).elim
  · rfl

theorem roundedHighWeight_row_eq_response (p : DetuningRegime) (x : DetuningRow → ℕ)
    (i : DetuningRow) :
    (∑' j, p.roundedHighWeight i j*(x j : ℝ)) = (p.highRowResponseNat x i : ℝ)/100000000 := by
  let J := (Finset.Icc (-5 : ℤ) 4).product (Finset.Icc (i.2-2) (i.2+2))
  let H := Finset.Icc (-2 : ℤ) 2
  have hOff (j : DetuningRow) (hj : j ∉ J) : p.roundedHighWeight i j*(x j : ℝ) = 0 := by
    unfold roundedHighWeight
    rw [show (∑ f : Fin 5, (sharpenedRoundedModulus
        (p.fullHighLaurentCoefficient (i,j,(f.val : ℤ)-2)) : ℝ)/100000000) = 0 by
      apply Finset.sum_eq_zero
      intro f _
      rw [p.fullHighLaurentCoefficient_eq_zero_outside _ (fun h => hj (Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr h.2.1,Finset.mem_Icc.mpr (by
          have hV : (i.2-j.2).natAbs ≤ 2 := h.2.2.1
          omega)⟩)),
        sharpenedRoundedModulus_zero, Nat.cast_zero, zero_div], zero_mul]
  rw [tsum_eq_sum hOff]
  have hH : (Finset.univ : Finset (Fin 5)).image (fun h => (h.val : ℤ)-2) = H := by decide +kernel
  have hRow (j : DetuningRow) : p.roundedHighWeight i j*(x j : ℝ) =
      ∑ h ∈ H, ((sharpenedRoundedModulus (p.fullHighLaurentCoefficient (i,j,h))*x j : ℕ) : ℝ)/
        100000000 := by
    unfold roundedHighWeight
    rw [Finset.sum_mul, ← hH, Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro h _
      push_cast
      ring
    · intro a _ b _ h
      apply Fin.ext
      change (a.val : ℤ)-2 = (b.val : ℤ)-2 at h
      omega
  simp_rw [hRow]
  let f (k : HorizontalLaurentKey) : ℝ :=
    ((sharpenedRoundedModulus (p.fullHighLaurentCoefficient k)*x k.2.1 : ℕ) : ℝ)/100000000
  change (∑ j ∈ J, ∑ h ∈ H, f (i,j,h)) = _
  rw [← Finset.sum_product J H (fun j : DetuningRow × ℤ => f (i,j))]
  let M := (J.product H).image (fun j : DetuningRow × ℤ => (i,j))
  have hInj : Function.Injective (fun j : DetuningRow × ℤ => ((i,j) : HorizontalLaurentKey)) := by
    intro a b h
    exact congrArg Prod.snd h
  change (∑ j ∈ J.product H, f (i,j)) = _
  rw [← Finset.sum_image (f := f) (fun _ _ _ _ h => hInj h)]
  have hKeys : highRowKeys i ⊆ M := by
    intro k hk
    obtain ⟨hk1,hk2⟩ := Finset.mem_filter.mp hk
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hk1
    let k := slotKeyAt i s
    have hS := highLaurentSlotKey_support s (slotLayerAt i s)
    change (-5 ≤ k.1.1 ∧ k.1.1 ≤ 4) ∧ (-5 ≤ k.2.1.1 ∧ k.2.1.1 ≤ 4) ∧
      (k.1.2-k.2.1.2).natAbs ≤ 2 ∧ k.2.2.natAbs ≤ 2 at hS
    change k ∈ M
    apply Finset.mem_image.mpr
    refine ⟨k.2,Finset.mem_product.mpr ⟨?_,?_⟩,Prod.ext hk2.symm rfl⟩
    · refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hS.2.1,Finset.mem_Icc.mpr ?_⟩
      have h := hS.2.2.1
      rw [show k.1 = i from hk2] at h
      omega
    · exact Finset.mem_Icc.mpr (by have h := hS.2.2.2; omega)
  have hOffKeys (k : HorizontalLaurentKey) (hk : k ∈ M) (hk' : k ∉ highRowKeys i) : f k = 0 := by
    obtain ⟨⟨j,h⟩,_,rfl⟩ := Finset.mem_image.mp hk
    simp [f,p.highCoeff_eq_zero_off_keys i j h hk',sharpenedRoundedModulus_zero]
  rw [← Finset.sum_subset hKeys hOffKeys]
  simp only [highRowResponseNat, Nat.cast_sum, Finset.sum_div,f,p.fullHighLaurentCoefficientCode_eq]

end PeriodicAcoustic.Class65.DetuningRegime
