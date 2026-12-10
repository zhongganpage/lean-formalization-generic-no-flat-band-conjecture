import PeriodicAcoustic.Class65HighSlotRowBound
import PeriodicAcoustic.Class62HighIntegerDenominator

/-! Gaussian integer numerators at both Class 65 heights. Only the
crossing denominator depends on the vertical layer. -/

open scoped ComplexConjugate

namespace PeriodicAcoustic.Class65.DetuningRegime

open Class59 Class62

def axialMomentumInt (p : DetuningRegime) (n : ℤ) : DetuningIntegerComplex :=
  (10*n+5,p.imagTenths)

private theorem axialMomentumInt_toComplex (p : DetuningRegime) (n : ℤ) :
    detuningIntToComplex (p.axialMomentumInt n) = 10*GaussianRat.toComplex (p.axialMomentum n) := by
  cases p <;> apply Complex.ext <;>
    norm_num [axialMomentumInt,detuningIntToComplex,axialMomentum,GaussianRat.toComplex_eq,
      theta,imagTenths,Complex.mul_re,Complex.mul_im,Rat.cast_add] <;> ring

def axialHopInt (p : DetuningRegime) (n : ℤ) (a : AxialHop) : DetuningIntegerComplex :=
  detuningIntMul (detuningIntMul (p.axialMomentumInt n) (p.axialMomentumInt (n-axialHopLabel a 0)))
    (detuningIntAxial a)

private theorem axialHopInt_toComplex (p : DetuningRegime) (n : ℤ) (a : AxialHop) :
    detuningIntToComplex (p.axialHopInt n a) = 20000*GaussianRat.toComplex (p.axialHopGaussian n a) := by
  simp only [axialHopInt,detuningIntToComplex_mul,p.axialMomentumInt_toComplex,
    detuningIntToComplex_axial,axialHopGaussian,map_mul]
  ring

def crossingInt (p : DetuningRegime) : DetuningIntegerComplex := (0,p.removedCrossingTenThousand)

private theorem crossingInt_toComplex (p : DetuningRegime) (r : ℤ) :
    detuningIntToComplex p.crossingInt = (10000*(2*(r : ℂ)-1))*GaussianRat.toComplex (p.crossingEntry r) := by
  have h := p.crossingEntry_freeDifference 0 0 r 0
  rw [horizontalSymbol_verticalDifference] at h
  have he : detuningIntToComplex p.crossingInt =
      10000*(Complex.I*((p.removedCrossing : ℝ) : ℂ)) := by
    rw [p.removedCrossing_exact]
    apply Complex.ext <;>
      norm_num [crossingInt,detuningIntToComplex,Complex.mul_re,Complex.mul_im]
    all_goals ring
  rw [he,← h]
  push_cast
  ring

def highSlotIntNumerator (p : DetuningRegime) (s : HighLaurentSlot) : DetuningIntegerComplex :=
  let (i,j) := slotEndpoints s 0
  let a := s.2.2.2
  let x := if s.2.1 then detuningIntNeg (detuningIntConj p.crossingInt) else p.crossingInt
  if s.2.2.1 then detuningIntNeg (detuningIntMul x (p.axialHopInt j.1 a))
  else detuningIntMul (detuningIntConj (p.axialHopInt i.1 a)) x

theorem highSlotIntNumerator_scaled (p : DetuningRegime) (s : HighLaurentSlot) (r : ℤ)
    (hr : ¬ (r.natAbs ≤ p.strip ∧ (r-1).natAbs ≤ p.strip)) :
    detuningIntToComplex (p.highSlotIntNumerator s) =
      (200000000*(2*(r : ℂ)-1))*GaussianRat.toComplex (p.highLaurentSlotCoefficient s r) := by
  obtain ⟨n,d,b,a⟩ := s
  cases d <;> cases b <;>
    simp only [highSlotIntNumerator, highLaurentSlotCoefficient, detunedCrossingGaussian, hr,
      Bool.false_eq_true, ite_true, ite_false, detuningIntToComplex_mul, detuningIntToComplex_neg,
      detuningIntToComplex_conj, p.crossingInt_toComplex r, p.axialHopInt_toComplex,
      map_neg,map_mul,map_sub,map_intCast,map_ofNat,map_one,GaussianRat.toComplex_star] <;> ring

theorem highSlotOutputOffset_mem (s : HighLaurentSlot) :
    -2 ≤ (highLaurentSlotKey s 0).1.2 ∧ (highLaurentSlotKey s 0).1.2 ≤ 1 := by
  obtain ⟨n,d,b,a⟩ := s
  have ha := axialHopLabel_vertical_le a
  cases d <;> cases b <;>
    simp only [highLaurentSlotKey,slotEndpoints,hopInputRow,Bool.false_eq_true,ite_false,ite_true] <;> omega

def highLocalSlotInt (p : DetuningRegime) (i : DetuningRow) (s : HighLaurentSlot) :
    DetuningIntegerComplex :=
  let d := (highLaurentSlotKey s 0).1.2
  let r := slotLayerAt i s
  if r.natAbs ≤ p.strip ∧ (r-1).natAbs ≤ p.strip then 0
  else detuningIntScale (highLocalComplement i.2 d) (p.highSlotIntNumerator s)

theorem highLocalSlotInt_exact (p : DetuningRegime) (i : DetuningRow) (s : HighLaurentSlot) :
    detuningIntToComplex (p.highLocalSlotInt i s) =
      (200000000*(highLocalDenominator i.2 : ℂ)) *
        GaussianRat.toComplex (p.highLaurentSlotCoefficient s (slotLayerAt i s)) := by
  let r := slotLayerAt i s
  let d := (highLaurentSlotKey s 0).1.2
  by_cases hr : r.natAbs ≤ p.strip ∧ (r-1).natAbs ≤ p.strip
  · have hr' : (slotLayerAt i s).natAbs ≤ p.strip ∧ (slotLayerAt i s-1).natAbs ≤ p.strip := hr
    have hz : detuningIntToComplex 0 = 0 := by apply Complex.ext <;> simp [detuningIntToComplex]
    obtain ⟨n,rev,side,a⟩ := s
    cases rev <;> cases side <;>
      simp [highLocalSlotInt,highLaurentSlotCoefficient,detunedCrossingGaussian,hr',hz]
  · change detuningIntToComplex
      (if r.natAbs ≤ p.strip ∧ (r-1).natAbs ≤ p.strip then 0
        else detuningIntScale (highLocalComplement i.2 d) (p.highSlotIntNumerator s)) = _
    rw [ite_eq_right hr,detuningIntToComplex_scale,p.highSlotIntNumerator_scaled s r hr,
      highLocalDenominator_eq i.2 d (highSlotOutputOffset_mem s)]
    change _ = 200000000*(((2*r-1)*highLocalComplement i.2 d : ℤ) : ℂ)*
      GaussianRat.toComplex (p.highLaurentSlotCoefficient s r)
    push_cast
    ring

end PeriodicAcoustic.Class65.DetuningRegime
