import PeriodicAcoustic.ShellGradientProduct

/-! Conjugating a finite Fourier Bloch vector reflects its labels and moves
it to the opposite phase. The shifted gradient acquires an extra minus sign. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

private def reflectFourierIndex : Index ↪ Index := ⟨fun n => -n,neg_injective⟩

/-- Reflection of a finite Fourier support through the origin. -/
def reflectedFourierSupport (S : Finset Index) : Finset Index := S.map reflectFourierIndex

@[simp] theorem neg_mem_reflectedFourierSupport_iff (S : Finset Index) (n : Index) :
    -n ∈ reflectedFourierSupport S ↔ n ∈ S := by
  change reflectFourierIndex n ∈ S.map reflectFourierIndex ↔ n ∈ S
  exact Finset.mem_map' reflectFourierIndex

theorem momentum_neg_phase_neg_index (k : Phase) (n : Index) (i : Fin 3) :
    momentum (-k) (-n) i = -momentum k n i := by
  simp [momentum]
  ring

/-- Coefficient reflection and conjugation on a finite form vector. -/
def finiteFourierConjugateFormVector {k : Phase} (u : FormVector k)
    (S : Finset Index) : FormVector (-k) where
  val := fourierPolynomial (reflectedFourierSupport S) (fun n => conj (mFourierCoeff u.val (-n)))
  grad i := fourierPolynomial (reflectedFourierSupport S) (fun n => -conj (mFourierCoeff (u.grad i) (-n)))
  grad_coeff i n := by
    have hm : momentum (-k) n i = -momentum k (-n) i := by
      simpa only [neg_neg] using momentum_neg_phase_neg_index k (-n) i
    by_cases hn : n ∈ reflectedFourierSupport S
    · simp only [fourierCoeff_polynomial,hn,ite_true,u.grad_coeff,map_mul,Complex.conj_ofReal,
        hm,Complex.ofReal_neg,neg_mul]
    · simp only [fourierCoeff_polynomial,hn,ite_false,mul_zero]

/-- The reflected form vector has no coefficients outside the reflected support. -/
theorem finiteFourierConjugateFormVector_support {k : Phase} (u : FormVector k)
    (S : Finset Index) (n : Index) (hn : n ∉ reflectedFourierSupport S) :
    mFourierCoeff (finiteFourierConjugateFormVector u S).val n = 0 := by
  simp [finiteFourierConjugateFormVector,fourierCoeff_polynomial,hn]

theorem finiteFourierConjugateFormVector_coeff_neg {k : Phase} (u : FormVector k)
    (S : Finset Index) {n : Index} (hn : n ∈ S) :
    mFourierCoeff (finiteFourierConjugateFormVector u S).val (-n) =
      conj (mFourierCoeff u.val n) := by
  simp [finiteFourierConjugateFormVector,fourierCoeff_polynomial,hn]

/-- In the periodic gauge, the reflected vector's shifted gradient is the
negative complex conjugate of the original shifted gradient. -/
theorem finiteFourierConjugateFormVector_grad_ae {k : Phase} (u : FormVector k)
    (S : Finset Index) (hS : ∀ n ∉ S, mFourierCoeff u.val n = 0) (i : Fin 3) :
    ∀ᵐ x ∂(volume : Measure Cell),
      (finiteFourierConjugateFormVector u S).grad i x = -conj (u.grad i x) := by
  filter_upwards [AxialResistance.polynomial_ae (reflectedFourierSupport S)
    (fun n => -conj (mFourierCoeff (u.grad i) (-n))),
    shiftedGradient_finite_fourier_ae u S hS i] with x hw hu
  change (fourierPolynomial (reflectedFourierSupport S)
    (fun n => -conj (mFourierCoeff (u.grad i) (-n))) : CellL2) x = _
  rw [hw,hu]
  simp only [scalarFourierValue,reflectedFourierSupport,Finset.sum_map,reflectFourierIndex,
    Function.Embedding.coeFn_mk,neg_neg,neg_mul,Finset.sum_neg_distrib,
    u.grad_coeff,map_sum,map_mul,Complex.conj_ofReal,mFourier_neg]

end PeriodicAcoustic
