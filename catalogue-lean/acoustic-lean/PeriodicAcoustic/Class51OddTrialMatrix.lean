import PeriodicAcoustic.Class49LowWindow
import PeriodicAcoustic.CutoffCommutator

/-! The rational real parts of the literal side-phase Bloch entries, in
units of π². The imaginary first-harmonic coefficients are retained in the
physical tensor, while the trial uses real amplitudes. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class51

open Class49

private def realWeight (j : Fin 9) : ℚ :=
  (![-60,-5,30,-15,-15,0,0,0,98] j : ℚ)/200

private theorem weight_re (j : Fin 9) : (weight j).re = (realWeight j : ℝ) := by
  fin_cases j <;> norm_num [weight,realWeight]

private def rationalRealCoefficient (h : Index) (i j : Fin 3) : ℚ :=
  (if h = 0 ∧ i = j then (if i = 0 then 33/20 else 1) else 0) +
    if i = 0 ∧ j = 0 then
      ∑ q : Fin 9, ((if freq q = h then realWeight q else 0) +
        (if -freq q = h then realWeight q else 0))
    else 0

private theorem complex_re_ite (p : Prop) [Decidable p] (a b : ℂ) :
    (if p then a else b).re = if p then a.re else b.re := by
  split <;> rfl

private theorem rat_cast_ite (p : Prop) [Decidable p] (a b : ℚ) :
    ((if p then a else b : ℚ) : ℝ) = if p then (a : ℝ) else (b : ℝ) := by
  split <;> rfl

private theorem coefficient_re (h : Index) (i j : Fin 3) :
    (tensor.coefficient h i j).re = (rationalRealCoefficient h i j : ℝ) := by
  classical
  unfold TrigTensor.coefficient rationalRealCoefficient
  simp only [tensor,frequencies,Finset.sum_map,Complex.add_re,Complex.re_sum,complex_re_ite,
    Complex.ofReal_re,Complex.zero_re,Complex.conj_re,Rat.cast_add,rat_cast_ite,Rat.cast_zero,
    Rat.cast_one,Rat.cast_div,Rat.cast_ofNat,Rat.cast_sum]
  change
    (if h = 0 then (if i = j then (if i = 0 then (33/20 : ℝ) else 1) else 0) else 0) +
      (∑ q : Fin 9,
        ((if freq q = h then (if i = 0 ∧ j = 0 then (amplitude (freq q)).re else 0) else 0) +
          (if -freq q = h then (if i = 0 ∧ j = 0 then (amplitude (freq q)).re else 0) else 0))) = _
  simp only [amplitude_freq,weight_re]
  by_cases hij : i = 0 ∧ j = 0
  · obtain ⟨rfl,rfl⟩ := hij
    simp
  by_cases he : i = j
  · subst j
    have hn : i ≠ 0 := fun hz => hij ⟨hz,hz⟩
    simp [hn]
  · simp [hij,he]

private def rationalMomentum (n : Index) (j : Fin 3) : ℚ :=
  2*(n j : ℚ)+(if j = 0 then 0 else 1)

private theorem rationalMomentum_mul (n : Index) (j : Fin 3) :
    momentum sidePhase n j = Real.pi*(rationalMomentum n j : ℝ) := by
  fin_cases j <;> simp [momentum,sidePhase,rationalMomentum,
    show (2 : Fin 3) ≠ 0 by decide] <;> ring

/-- Exact real Bloch matrix data normalized by π² at the marked side phase. -/
def sidePhaseRationalEntry (m n : Index) : ℚ :=
  ∑ i, ∑ j, rationalMomentum m i*rationalRealCoefficient (m-n) i j*rationalMomentum n j

theorem sidePhaseRationalEntry_spec (m n : Index) :
    (tensor.blochEntry sidePhase m n).re = Real.pi^2*(sidePhaseRationalEntry m n : ℝ) := by
  have h (a b : ℝ) (z : ℂ) : (((a : ℂ)*z)*(b : ℂ)).re = a*z.re*b := by
    simp [Complex.mul_re]
  simp only [TrigTensor.blochEntry,Complex.re_sum,h,coefficient_re,rationalMomentum_mul,
    sidePhaseRationalEntry,Rat.cast_sum,Rat.cast_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end PeriodicAcoustic.Class51
