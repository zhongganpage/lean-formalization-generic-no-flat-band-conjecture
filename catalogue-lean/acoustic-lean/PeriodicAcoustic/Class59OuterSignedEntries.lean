import PeriodicAcoustic.Class59RetainedSignedMatrix

/-! The reflected outer blocks of the divided signed form are exactly the
baseline and three source squares, before retaining any output rows. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class59

def outerLabel (s : Bool) (n : ℤ) : ℤ := if s then -1-n else n

def outerSquareWeight (a : Fin 3) (n : ℤ) (y : Class43.TransverseCell) : ℝ :=
  2*retainedSquareCoeff a y*(axialMomentumReal n-(retainedSquareDegree a : ℝ)/2)

/-- Summed entry of one square on the zero-extended positive outer block,
with the coefficients conjugated on the reflected side. -/
def outerSquareEntry (a : Fin 3) (s : Bool) (n m : ℤ) (y : Class43.TransverseCell) : ℂ :=
  let d := (retainedSquareDegree a : ℤ)
  if n = m then (outerSquareWeight a n y+outerSquareWeight a (n+d) y : ℝ)
  else if n-m = d then (outerSquareWeight a n y : ℂ)*retainedSquarePhaseOnSide a s y
  else if n-m = -d then (outerSquareWeight a m y : ℂ)*conj (retainedSquarePhaseOnSide a s y)
  else 0

private def outerHarmonic (a : Fin 3) (s : Bool) (r : ℤ) (y : Class43.TransverseCell) : ℂ :=
  let d := (retainedSquareDegree a : ℤ)
  if r = 0 then 2
  else if r = d then retainedSquarePhaseOnSide a s y
  else if r = -d then conj (retainedSquarePhaseOnSide a s y)
  else 0

private theorem outerSquareEntry_eq (a : Fin 3) (s : Bool) (n m : ℤ) (y : Class43.TransverseCell) :
    outerSquareEntry a s n m y =
      ((axialMomentumReal n+axialMomentumReal m : ℝ) : ℂ) *
        (retainedSquareCoeff a y : ℂ)*outerHarmonic a s (n-m) y := by
  let d : ℤ := retainedSquareDegree a
  change (if n = m then ((outerSquareWeight a n y+outerSquareWeight a (n+d) y : ℝ) : ℂ)
    else if n-m = d then (outerSquareWeight a n y : ℂ)*retainedSquarePhaseOnSide a s y
    else if n-m = -d then (outerSquareWeight a m y : ℂ)*conj (retainedSquarePhaseOnSide a s y)
    else 0) =
    ((axialMomentumReal n+axialMomentumReal m : ℝ) : ℂ)*(retainedSquareCoeff a y : ℂ)*
      (if n-m = 0 then 2 else if n-m = d then retainedSquarePhaseOnSide a s y
        else if n-m = -d then conj (retainedSquarePhaseOnSide a s y) else 0)
  by_cases hd : n = m
  · subst m
    simp only [ite_true,sub_self,outerSquareWeight,axialMomentumReal,d]
    push_cast
    ring
  · have hd0 : n-m ≠ 0 := sub_ne_zero.mpr hd
    by_cases hp : n-m = d
    · have hn : n = m+d := by omega
      rw [ite_eq_right hd,ite_eq_right hd0,ite_eq_left hp,ite_eq_left hp,hn]
      simp only [outerSquareWeight,axialMomentumReal,d]
      push_cast
      ring
    · by_cases hm : n-m = -d
      · have hn : m = n+d := by omega
        rw [ite_eq_right hd,ite_eq_right hd0,ite_eq_right hp,ite_eq_right hp,
          ite_eq_left hm,ite_eq_left hm,hn]
        simp only [outerSquareWeight,axialMomentumReal,d]
        push_cast
        ring
      · simp only [hd,hd0,hp,hm,ite_false,mul_zero]

private theorem axialSliceFourierCoeff_eq_outerHarmonics_pos (r : ℤ) (y : Class43.TransverseCell) :
    Class37.axialSliceFourierCoeff Class49.alpha y r =
      (if r = 0 then (signedBaseline y : ℂ) else 0) +
        ∑ a, (retainedSquareCoeff a y : ℂ)*outerHarmonic a false r y := by
  rw [Class56.axialSliceFourierCoeff_alpha_explicit]
  have d₀ : retainedSquareDegree 0 = 2 := rfl
  have d₁ : retainedSquareDegree 1 = 1 := rfl
  have d₂ : retainedSquareDegree 2 = 1 := rfl
  have c₀ : retainedSquareCoeff 0 y = 49/100 := rfl
  have c₁ : retainedSquareCoeff 1 y = (3/20)*axialCosineLoss y := rfl
  have c₂ : retainedSquareCoeff 2 y = (1/10)*axialCosineLoss y := rfl
  have p₀ : retainedSquarePhase 0 y = fourier 1 (y 1) := rfl
  have p₁ : retainedSquarePhase 1 y = fourier 1 (y 0) := rfl
  have p₂ : retainedSquarePhase 2 y = -Complex.I*(fourier 1 (y 0)*fourier 1 (y 1)) := rfl
  simp only [Fin.sum_univ_three,outerHarmonic,d₀,d₁,d₂,c₀,c₁,c₂,retainedSquarePhaseOnSide,
    Bool.false_eq_true,ite_false,p₀,p₁,p₂,Nat.cast_ofNat,Nat.cast_one]
  by_cases h0 : r = 0
  · subst r
    norm_num [signedBaseline,Class56.axialAverage,axialCosineLoss,diagonalCosineLoss]
    ring
  · by_cases h1 : r = 1
    · subst r
      norm_num [Class56.firstAxialHarmonic,axialCosineLoss]
      ring
    · by_cases h2 : r = 2
      · subst r
        norm_num [Class56.secondAxialHarmonic]
      · by_cases hm1 : r = -1
        · subst r
          norm_num [Class56.firstAxialHarmonic,axialCosineLoss,map_mul,map_sub,map_div₀,map_neg,map_ofNat]
          ring
        · by_cases hm2 : r = -2
          · subst r
            norm_num [Class56.secondAxialHarmonic,map_mul,map_div₀,map_ofNat]
          · norm_num [h0,h1,h2,hm1,hm2]

private theorem outerHarmonic_conj (a : Fin 3) (r : ℤ) (y : Class43.TransverseCell) :
    conj (outerHarmonic a false r y) = outerHarmonic a true r y := by
  let d : ℤ := retainedSquareDegree a
  let φ := retainedSquarePhase a y
  change conj (if r = 0 then (2:ℂ) else if r = d then φ else if r = -d then conj φ else 0) =
    if r = 0 then 2 else if r = d then conj φ else if r = -d then conj (conj φ) else 0
  by_cases h₀ : r = 0
  · rw [ite_eq_left h₀,ite_eq_left h₀]
    exact map_ofNat (starRingEnd ℂ) 2
  · rw [ite_eq_right h₀,ite_eq_right h₀]
    by_cases h₁ : r = d
    · rw [ite_eq_left h₁,ite_eq_left h₁]
    · rw [ite_eq_right h₁,ite_eq_right h₁]
      by_cases h₂ : r = -d
      · rw [ite_eq_left h₂,ite_eq_left h₂]
      · rw [ite_eq_right h₂,ite_eq_right h₂,map_zero]

private theorem axialSliceFourierCoeff_eq_outerHarmonics (s : Bool) (n m : ℤ)
    (y : Class43.TransverseCell) :
    Class37.axialSliceFourierCoeff Class49.alpha y (outerLabel s n-outerLabel s m) =
      (if n = m then (signedBaseline y : ℂ) else 0) +
        ∑ a, (retainedSquareCoeff a y : ℂ)*outerHarmonic a s (n-m) y := by
  cases s
  · simpa only [outerLabel,Bool.false_eq_true,ite_false,sub_eq_zero] using
      axialSliceFourierCoeff_eq_outerHarmonics_pos (n-m) y
  · have hl : outerLabel true n-outerLabel true m = -(n-m) := by
      simp only [outerLabel,ite_true]
      ring
    rw [hl,Class38.axialSliceFourierCoeff_neg,axialSliceFourierCoeff_eq_outerHarmonics_pos,
      map_add,map_sum]
    simp only [sub_eq_zero,apply_ite,Complex.conj_ofReal,map_zero,map_mul,outerHarmonic_conj]

private theorem signedMomentumFactor_outer (s : Bool) {n m : ℤ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    signedMomentumFactor (outerLabel s n) (outerLabel s m) =
      ((axialMomentumReal n+axialMomentumReal m : ℝ) : ℂ) := by
  have hSign (s : Bool) {n : ℤ} (hn : 1 ≤ n) :
      axialSign (outerLabel s n) = if s then -1 else 1 := by
    cases s
    · simp [outerLabel,axialSign,show 0 ≤ n by omega]
    · simp [outerLabel,axialSign,show ¬ n ≤ -1 by omega]
  rw [signedMomentumFactor_same_sign _ _ ((hSign s hm).trans (hSign s hn).symm),hSign s hn]
  cases s
  · simp [outerLabel,axialMomentumReal]
  · simp [outerLabel,axialMomentumReal]
    ring

/-- Exact signed coefficient identity before retaining the first three
outputs. Different signs in the reflected halves only conjugate phases. -/
theorem signedOuterAxialEntry_eq (s : Bool) {n m : ℤ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (y : Class43.TransverseCell) :
    signedMomentumFactor (outerLabel s n) (outerLabel s m) *
        Class37.axialSliceFourierCoeff Class49.alpha y (outerLabel s n-outerLabel s m) =
      (if n = m then ((2*axialMomentumReal n*signedBaseline y : ℝ) : ℂ) else 0) +
        ∑ a, outerSquareEntry a s n m y := by
  rw [signedMomentumFactor_outer s hn hm,axialSliceFourierCoeff_eq_outerHarmonics,
    mul_add,Finset.mul_sum]
  simp_rw [outerSquareEntry_eq,mul_assoc]
  congr 1
  split
  · rename_i h
    subst m
    push_cast
    ring
  · rw [mul_zero]

theorem differentOuterAxialEntry_zero {n m : ℤ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (s : Bool) (y : Class43.TransverseCell) :
    Class37.axialSliceFourierCoeff Class49.alpha y (outerLabel s n-outerLabel (!s) m) = 0 := by
  rw [Class56.axialSliceFourierCoeff_alpha_explicit]
  cases s <;> simp only [outerLabel,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true] <;>
    split_ifs <;> first | omega | simp

end PeriodicAcoustic.Class59
