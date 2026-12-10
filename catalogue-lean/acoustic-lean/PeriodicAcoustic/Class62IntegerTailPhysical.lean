import PeriodicAcoustic.Class62IntegerTailRounding
import PeriodicAcoustic.Class62GlobalWitness

/-! Convert the exact high row into the outward monotone static boundary
sum, using the fixed physical seed at every incident tail coordinate. -/

open scoped BigOperators

namespace PeriodicAcoustic.Class62

private theorem highLocalStaticSlot_offset {n : ℤ} {k : HorizontalLaurentKey}
    {a : ℤ × DetuningIntegerComplex} (ha : a ∈ highLocalStaticSlots n k) :
    -2 ≤ a.1 ∧ a.1 ≤ 1 := by
  unfold highLocalStaticSlots at ha
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp ha
  exact highSlot_output_offset_mem s

private noncomputable def detuningIntComplexAdd : DetuningIntegerComplex →+ ℂ where
  toFun := detuningIntToComplex
  map_zero' := by apply Complex.ext <;> simp [detuningIntToComplex]
  map_add' := by intro a b; apply Complex.ext <;> simp [detuningIntToComplex]

private theorem list_sum_map_div (L : List ℂ) (d : ℂ) :
    (L.map (· / d)).sum = L.sum/d := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih,add_div]

private theorem norm_list_sum_le_tail (L : List ℂ) :
    ‖L.sum‖ ≤ (L.map (fun a => ‖a‖)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
      simp only [List.sum_cons,List.map_cons]
      exact (norm_add_le _ _).trans (add_le_add_right ih _)

theorem fullHighCoefficient_translated_tail_le (p : DetuningRow) (k : HorizontalLaurentKey)
    (hk : k.1 = (p.1,0)) (hr : 29 ≤ p.2.natAbs) :
    let s : ℤ := if 0 ≤ p.2 then 29 else -29
    ‖GaussianRat.toComplex (fullHighCoefficient sharpenedGrid.strip (translateHighKey p.2 k))‖ ≤
      (((highLocalStaticSlots p.1 k).map (sharpenedTailSlotRounding s)).sum : ℝ)/100000000 := by
  dsimp only
  let s : ℤ := if 0 ≤ p.2 then 29 else -29
  let L := highLocalStaticSlots p.1 k
  let D : ℂ := 10000000*(highLocalDenominator p.2 : ℂ)
  let z := fullHighCoefficient sharpenedGrid.strip (translateHighKey p.2 k)
  let Z (a : ℤ × DetuningIntegerComplex) := detuningIntToComplex a.2 /
    (10000000*((2*(p.2-a.1)-1 : ℤ) : ℂ))
  have hKey : (translateHighKey p.2 k).1 = p := by simp [translateHighKey,hk]
  have hD : D ≠ 0 := mul_ne_zero (by norm_num) (by
    exact_mod_cast (highLocalDenominator_ne_zero p.2))
  have hSum := localFastHighIntNumerator_exact sharpenedGrid.strip p (translateHighKey p.2 k)
  rw [← highLocalStaticInt_sum_eq,localFastHighCoefficient_eq _ _ _ hKey,localHighCoefficient_eq_full] at hSum
  change detuningIntComplexAdd ((L.map (highLocalStaticInt sharpenedGrid.strip p.2)).sum) =
    D*GaussianRat.toComplex z at hSum
  rw [map_list_sum] at hSum
  have hZ : GaussianRat.toComplex z = (L.map Z).sum := by
    have hDiv : GaussianRat.toComplex z =
        (List.map detuningIntComplexAdd (List.map (highLocalStaticInt sharpenedGrid.strip p.2) L)).sum/D :=
      (eq_div_iff hD).mpr (by rw [mul_comm, ← hSum])
    rw [hDiv]
    rw [← list_sum_map_div, List.map_map,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a ha
    have hOff := highLocalStaticSlot_offset ha
    have hUpper : ¬ ((p.2-a.1).natAbs ≤ sharpenedGrid.strip ∧
        (p.2-a.1-1).natAbs ≤ sharpenedGrid.strip) := by
      change ¬ ((p.2-a.1).natAbs ≤ 17 ∧ (p.2-a.1-1).natAbs ≤ 17)
      omega
    change detuningIntToComplex (highLocalStaticInt sharpenedGrid.strip p.2 a)/D = Z a
    unfold highLocalStaticInt D Z
    dsimp only
    rw [ite_eq_right hUpper,detuningIntToComplex_scale,
      highLocalDenominator_eq p.2 a.1 hOff,Int.cast_mul]
    have hd : ((2*(p.2-a.1)-1 : ℤ) : ℂ) ≠ 0 := by
      exact_mod_cast (show (2*(p.2-a.1)-1 : ℤ) ≠ 0 by omega)
    have hc : (highLocalComplement p.2 a.1 : ℂ) ≠ 0 := by
      intro hz
      have hEq := congrArg (fun n : ℤ => (n : ℂ)) (highLocalDenominator_eq p.2 a.1 hOff)
      rw [Int.cast_mul,hz,mul_zero] at hEq
      exact hD (by simp [D,hEq])
    field_simp
  change ‖GaussianRat.toComplex z‖ ≤ ((L.map (sharpenedTailSlotRounding s)).sum : ℝ)/100000000
  rw [hZ]
  apply (norm_list_sum_le_tail _).trans
  rw [List.map_map]
  have hLe (a : ℤ × DetuningIntegerComplex) (ha : a ∈ L) :
      ‖Z a‖ ≤ (sharpenedTailSlotRounding s a : ℝ)/100000000 := by
    have hOff := highLocalStaticSlot_offset ha
    apply norm_tailSlot_le_rounded_boundary
    dsimp only [s]
    split <;> omega
  have hNat : ((L.map (sharpenedTailSlotRounding s)).sum : ℝ)/100000000 =
      (L.map (fun a => (sharpenedTailSlotRounding s a : ℝ)/100000000)).sum := by
    induction L with
    | nil => simp
    | cons a L ih =>
        simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_div,ih]
  rw [hNat]
  exact List.sum_le_sum (fun a ha => hLe a ha)

end PeriodicAcoustic.Class62

