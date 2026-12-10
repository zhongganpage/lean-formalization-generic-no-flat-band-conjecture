import PeriodicAcoustic.Class62GlobalHighCoefficientTerms

/-! Exact integer numerators for the detuned high Laurent slots. -/

open scoped ComplexConjugate

namespace PeriodicAcoustic.Class62

open Class59

abbrev DetuningIntegerComplex := ℤ × ℤ

def detuningIntMul (a b : DetuningIntegerComplex) : DetuningIntegerComplex :=
  (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)

def detuningIntConj (a : DetuningIntegerComplex) : DetuningIntegerComplex :=
  (a.1,-a.2)

def detuningIntNeg (a : DetuningIntegerComplex) : DetuningIntegerComplex :=
  (-a.1,-a.2)

def detuningIntMoment (n : ℤ) : DetuningIntegerComplex := (10*n+5,7)

def detuningIntAxial : AxialHop → DetuningIntegerComplex
  | none => (330,0)
  | some (j,negative) =>
    let a := (![(-60 : ℤ),-5,30,-15,-15,0,0,0,98] j, ![(0 : ℤ),0,0,0,0,-20,10,10,0] j)
    if negative then detuningIntConj a else a

def detuningIntCrossing (n : ℤ) : DetuningIntegerComplex :=
  if n = -1 ∨ n = 2 then (735,0) else (0,434)

def detuningIntHop (n : ℤ) (a : AxialHop) : DetuningIntegerComplex :=
  detuningIntMul (detuningIntMul (detuningIntMoment n) (detuningIntMoment (n-axialHopLabel a 0)))
    (detuningIntAxial a)

/-- The two real integers in the Gaussian high numerator, with denominator
`10^7(2r-1)` on the detuned layers. -/
def highSlotIntNumerator (s : HighLaurentSlot) : DetuningIntegerComplex :=
  let (i,j) := highSlotEndpoints s 0
  let a := s.2.2.2
  let x := detuningIntCrossing (highLaurentTop s.1)
  let x := if s.2.1 then detuningIntNeg (detuningIntConj x) else x
  if s.2.2.1 then detuningIntNeg (detuningIntMul x (detuningIntHop j.1 a))
  else detuningIntMul (detuningIntConj (detuningIntHop i.1 a)) x

noncomputable def detuningIntToComplex (a : DetuningIntegerComplex) : ℂ :=
  ⟨a.1,a.2⟩

@[simp] theorem detuningIntToComplex_mul (a b : DetuningIntegerComplex) :
    detuningIntToComplex (detuningIntMul a b) = detuningIntToComplex a * detuningIntToComplex b := by
  apply Complex.ext <;> simp [detuningIntToComplex, detuningIntMul, Complex.mul_re, Complex.mul_im]

@[simp] theorem detuningIntToComplex_conj (a : DetuningIntegerComplex) :
    detuningIntToComplex (detuningIntConj a) = conj (detuningIntToComplex a) := by
  apply Complex.ext <;> simp [detuningIntToComplex, detuningIntConj]

@[simp] theorem detuningIntToComplex_neg (a : DetuningIntegerComplex) :
    detuningIntToComplex (detuningIntNeg a) = -detuningIntToComplex a := by
  apply Complex.ext <;> simp [detuningIntToComplex, detuningIntNeg]

private theorem detuningIntToComplex_moment (n : ℤ) :
    detuningIntToComplex (detuningIntMoment n) = 10 * GaussianRat.toComplex (sharpenedAxialMomentum n) := by
  apply Complex.ext <;>
    norm_num [detuningIntToComplex, detuningIntMoment, GaussianRat.toComplex_eq, sharpenedAxialMomentum,
      Complex.mul_re, Complex.mul_im, Rat.cast_add]; ring

theorem detuningIntToComplex_axial (a : AxialHop) :
    detuningIntToComplex (detuningIntAxial a) = 200 * GaussianRat.toComplex (sharpenedAxialCoefficient a) := by
  rcases a with _ | ⟨j,b⟩
  · apply Complex.ext <;>
      norm_num [detuningIntToComplex, detuningIntAxial, GaussianRat.toComplex_eq,
        sharpenedAxialCoefficient, Complex.mul_re, Complex.mul_im]
  · fin_cases j <;> cases b <;> apply Complex.ext <;>
      norm_num [detuningIntToComplex, detuningIntAxial, detuningIntConj, GaussianRat.toComplex_eq,
        sharpenedAxialCoefficient, Complex.mul_re, Complex.mul_im, QuadraticAlgebra.re_star,
        QuadraticAlgebra.im_star]

private theorem detuningIntToComplex_hop (n : ℤ) (a : AxialHop) :
    detuningIntToComplex (detuningIntHop n a) =
      20000 * GaussianRat.toComplex (sharpenedAxialHopGaussian n a) := by
  simp only [detuningIntHop, detuningIntToComplex_mul, detuningIntToComplex_moment,
    detuningIntToComplex_axial, sharpenedAxialHopGaussian, map_mul]
  ring

private theorem detuningIntToComplex_crossing (n : ℤ) (h : -1 ≤ n ∧ n ≤ 2) :
    detuningIntToComplex (detuningIntCrossing n) = 500 * secondCenterShiftCoefficient n := by
  have hn : n = -1 ∨ n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases hn with rfl|rfl|rfl|rfl <;> apply Complex.ext <;>
    norm_num [detuningIntToComplex, detuningIntCrossing, secondCenterShiftCoefficient,
      Complex.mul_re, Complex.mul_im]

theorem highSlotCoefficient_eq_intNumerator (strip : ℕ) (s : HighLaurentSlot) (r : ℤ) :
    GaussianRat.toComplex (highSlotCoefficient strip s r) =
      if r.natAbs ≤ strip ∧ (r-1).natAbs ≤ strip then 0 else
        detuningIntToComplex (highSlotIntNumerator s) / (10000000 * ((2*(r : ℝ)-1 : ℝ) : ℂ)) := by
  have hn := highLaurentTop_mem s.1
  by_cases hr : r.natAbs ≤ strip ∧ (r-1).natAbs ≤ strip
  · unfold highSlotCoefficient detunedSecondCenterGaussian
    simp only [ite_eq_left hr, star_zero, neg_zero, zero_mul, mul_zero, ite_self, map_zero]
  · unfold highSlotCoefficient highSlotIntNumerator detunedSecondCenterGaussian
    simp only [ite_eq_right hr]
    rcases s with ⟨n,d,b,a⟩
    cases d <;> cases b <;>
      simp only [Bool.false_eq_true, ite_true, ite_false, map_neg, map_mul,
        GaussianRat.toComplex_star, sharpenedCrossingEntry_toComplex_exact _ r hn,
        detuningIntToComplex_mul, detuningIntToComplex_neg, detuningIntToComplex_conj,
        detuningIntToComplex_hop, detuningIntToComplex_crossing _ hn,
        map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, map_neg] <;>
      ring

end PeriodicAcoustic.Class62

