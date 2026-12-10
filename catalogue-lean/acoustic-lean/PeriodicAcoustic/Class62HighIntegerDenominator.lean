import PeriodicAcoustic.Class62HighIntegerNumerator
import PeriodicAcoustic.Class62FastLocalArithmetic

/-! Integer common-denominator evaluation of one grouped high Laurent
coefficient. Only the four incident top-layer denominators occur. -/

namespace PeriodicAcoustic.Class62

open Class59

def detuningIntScale (k : ℤ) (a : DetuningIntegerComplex) : DetuningIntegerComplex :=
  (k*a.1,k*a.2)

@[simp] theorem detuningIntToComplex_scale (k : ℤ) (a : DetuningIntegerComplex) :
    detuningIntToComplex (detuningIntScale k a) = (k : ℂ)*detuningIntToComplex a := by
  apply Complex.ext <;> simp [detuningIntScale,detuningIntToComplex,Complex.mul_re,Complex.mul_im]

def highLocalDenominator (v : ℤ) : ℤ :=
  (2*v+3)*(2*v+1)*(2*v-1)*(2*v-3)

def highLocalComplement (v d : ℤ) : ℤ :=
  if d = -2 then (2*v+1)*(2*v-1)*(2*v-3)
  else if d = -1 then (2*v+3)*(2*v-1)*(2*v-3)
  else if d = 0 then (2*v+3)*(2*v+1)*(2*v-3)
  else (2*v+3)*(2*v+1)*(2*v-1)

theorem highLocalDenominator_ne_zero (v : ℤ) : highLocalDenominator v ≠ 0 := by
  unfold highLocalDenominator
  repeat' apply mul_ne_zero
  all_goals omega

theorem highLocalDenominator_eq (v d : ℤ) (hd : -2 ≤ d ∧ d ≤ 1) :
    highLocalDenominator v = (2*(v-d)-1)*highLocalComplement v d := by
  have h : d = -2 ∨ d = -1 ∨ d = 0 ∨ d = 1 := by omega
  rcases h with rfl|rfl|rfl|rfl <;> norm_num [highLocalDenominator,highLocalComplement] <;> ring

theorem highSlot_output_offset_mem (s : HighLaurentSlot) :
    -2 ≤ (highSlotKey s 0).1.2 ∧ (highSlotKey s 0).1.2 ≤ 1 := by
  obtain ⟨n,d,b,a⟩ := s
  have ha := axialHopLabel_vertical_le a
  cases d <;> cases b <;>
    simp only [highSlotKey,highSlotEndpoints,highSlotHopInput,Bool.false_eq_true,ite_false,ite_true] <;> omega

def highLocalSlotInt (strip : ℕ) (p : DetuningRow) (k : HorizontalLaurentKey)
    (s : HighLaurentSlot) : DetuningIntegerComplex :=
  let d := (highSlotKey s 0).1.2
  let r := p.2-d
  if localFastHighKey p s = k then
    if r.natAbs ≤ strip ∧ (r-1).natAbs ≤ strip then 0
    else detuningIntScale (highLocalComplement p.2 d) (highSlotIntNumerator s)
  else 0

def localFastHighIntNumerator (strip : ℕ) (p : DetuningRow)
    (k : HorizontalLaurentKey) : DetuningIntegerComplex :=
  ((localFastHighSlots p).map (highLocalSlotInt strip p k)).sum

private theorem detuningIntToComplex_sum {ι : Type} (L : List ι) (f : ι → DetuningIntegerComplex) :
    detuningIntToComplex ((L.map f).sum) = ((L.map fun i => detuningIntToComplex (f i)).sum) := by
  induction L with
  | nil => apply Complex.ext <;> simp [detuningIntToComplex]
  | cons i L ih =>
      simp only [List.map_cons,List.sum_cons,← ih]
      apply Complex.ext <;> simp [detuningIntToComplex]

private theorem detuningIntToComplex_zero : detuningIntToComplex 0 = 0 := by
  apply Complex.ext <;> simp [detuningIntToComplex]

private theorem highLocalSlotInt_exact (strip : ℕ) (p : DetuningRow)
    (k : HorizontalLaurentKey) (s : HighLaurentSlot) :
    detuningIntToComplex (highLocalSlotInt strip p k s) =
      (10000000*(highLocalDenominator p.2 : ℂ)) *
        GaussianRat.toComplex (if localFastHighKey p s = k
          then highSlotCoefficient strip s (highSlotVerticalAt s p) else 0) := by
  unfold highLocalSlotInt
  dsimp only
  by_cases hk : localFastHighKey p s = k
  · simp only [ite_eq_left hk,highSlotCoefficient_eq_intNumerator,highSlotVerticalAt]
    let d := (highSlotKey s 0).1.2
    let r := p.2-d
    change (detuningIntToComplex (if r.natAbs ≤ strip ∧ (r-1).natAbs ≤ strip then 0 else
      detuningIntScale (highLocalComplement p.2 d) (highSlotIntNumerator s))) =
      (10000000*(highLocalDenominator p.2 : ℂ)) *
        (if r.natAbs ≤ strip ∧ (r-1).natAbs ≤ strip then 0 else
          detuningIntToComplex (highSlotIntNumerator s) / (10000000*((2*(r:ℝ)-1 : ℝ):ℂ)))
    split
    · simp [detuningIntToComplex_zero]
    · rw [detuningIntToComplex_scale, highLocalDenominator_eq p.2 d (highSlot_output_offset_mem s)]
      have hInt : (2*r-1 : ℤ) ≠ 0 := by omega
      have hr : ((2*(r : ℝ)-1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hInt
      rw [← mul_div_assoc]
      apply (eq_div_iff (mul_ne_zero (by norm_num) hr)).mpr
      dsimp only [r]
      push_cast
      ring
  · simp [hk,detuningIntToComplex_zero]

theorem localFastHighIntNumerator_exact (strip : ℕ) (p : DetuningRow) (k : HorizontalLaurentKey) :
    detuningIntToComplex (localFastHighIntNumerator strip p k) =
      (10000000 * (highLocalDenominator p.2 : ℂ)) *
        GaussianRat.toComplex (localFastHighCoefficient strip p k) := by
  unfold localFastHighIntNumerator localFastHighCoefficient
  rw [detuningIntToComplex_sum]
  rw [map_list_sum]
  simp only [List.map_map,Function.comp_apply,← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun s _ => highLocalSlotInt_exact strip p k s)

end PeriodicAcoustic.Class62

