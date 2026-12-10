import PeriodicAcoustic.Class65InteriorFastHighRows
import PeriodicAcoustic.Class65HighIntegerNumerator
import PeriodicAcoustic.Class62HighIntegerRounding

/-! Round the modulus of each exactly grouped Gaussian integer
numerator only once, after the complex cancellations. -/

namespace PeriodicAcoustic.Class65.DetuningRegime

open Class62

private theorem detuningIntToComplex_listSum {α : Type} (L : List α) (f : α → DetuningIntegerComplex) :
    detuningIntToComplex ((L.map f).sum) = (L.map fun i => detuningIntToComplex (f i)).sum := by
  induction L with
  | nil => apply Complex.ext <;> simp [detuningIntToComplex]
  | cons i L ih =>
    simp only [List.map_cons,List.sum_cons,← ih]
    apply Complex.ext <;> simp [detuningIntToComplex]

def rowLaurentGroupNumerator (p : DetuningRegime) (i : DetuningRow)
    (g : RelativeLaurentGroup) : DetuningIntegerComplex :=
  (g.2.map (p.highLocalSlotInt i)).sum

theorem rowLaurentGroupNumerator_exact (p : DetuningRegime) (i : DetuningRow)
    (g : RelativeLaurentGroup) :
    detuningIntToComplex (p.rowLaurentGroupNumerator i g) =
      (200000000*(highLocalDenominator i.2 : ℂ)) *
        GaussianRat.toComplex ((g.2.map (fun s => p.highLaurentSlotCoefficient s (slotLayerAt i s))).sum) := by
  unfold rowLaurentGroupNumerator
  rw [detuningIntToComplex_listSum,map_list_sum]
  simp only [List.map_map,Function.comp_apply,← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun s _ => p.highLocalSlotInt_exact i s)

def rowLaurentGroupResponseInteger (p : DetuningRegime) (x : DetuningRow → ℕ)
    (i : DetuningRow) (g : RelativeLaurentGroup) : ℕ :=
  ceilSqrt (roundUpQuotient (detuningIntSquare (p.rowLaurentGroupNumerator i g))
    (4*(highLocalDenominator i.2).natAbs^2))*x (g.1.1,i.2+g.1.2.1)

theorem rowLaurentGroupResponseInteger_eq (p : DetuningRegime) (x : DetuningRow → ℕ)
    (i : DetuningRow) (g : RelativeLaurentGroup) :
    p.rowLaurentGroupResponseInteger x i g = p.rowLaurentGroupResponse x i g := by
  unfold rowLaurentGroupResponseInteger rowLaurentGroupResponse
  refine congrArg (fun c : ℕ => c*x (g.1.1,i.2+g.1.2.1)) ?_
  rw [← one_mul (detuningIntSquare _)]
  apply roundedIntGaussian_eq _ _ _ 200000000 1 4 (highLocalDenominator_ne_zero _) (by decide)
  · norm_num
  · exact p.rowLaurentGroupNumerator_exact i g

def highRowResponseInteger (p : DetuningRegime) (x : DetuningRow → ℕ) (i : DetuningRow) : ℕ :=
  if hi : -5 ≤ i.1 ∧ i.1 ≤ 4 then
    let a : Fin 10 := ⟨(i.1+5).toNat,by omega⟩
    ((rowLaurentGroups a).map (p.rowLaurentGroupResponseInteger x i)).sum
  else 0

theorem highRowResponseInteger_eq (p : DetuningRegime) (x : DetuningRow → ℕ) (i : DetuningRow) :
    p.highRowResponseInteger x i = p.highRowResponseNat x i := by
  rw [← p.highRowResponseFast_eq]
  unfold highRowResponseInteger highRowResponseFast
  by_cases hi : -5 ≤ i.1 ∧ i.1 ≤ 4
  · simp only [dite_eq_left hi]
    exact congrArg List.sum (List.map_congr_left fun g _ => p.rowLaurentGroupResponseInteger_eq x i g)
  · simp only [dite_eq_right hi]

end PeriodicAcoustic.Class65.DetuningRegime
