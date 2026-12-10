import PeriodicAcoustic.Class20BoundedFourierArray

/-! A summable axial lag envelope defines a bounded operator on every
optical Fourier slice, with the exact matrix entries. -/

noncomputable section

namespace PeriodicAcoustic.Class71

open Class20

abbrev OpticalAxialCoefficients := FourierCoefficients ℤ

private def axialLagReflect (n : ℤ) : ℤ ≃ ℤ where
  toFun j := n-j
  invFun j := n-j
  left_inv j := by change n-(n-j) = j; omega
  right_inv j := by change n-(n-j) = j; omega

theorem exists_opticalAxialMatrix_operator (K : ℤ → ℤ → ℂ) (e : ℤ → ℝ)
    (he : ∀ j, 0 ≤ e j) (hS : Summable e) (hK : ∀ n j, ‖K n (n-j)‖ ≤ e j) :
    ∃ T : OpticalAxialCoefficients →L[ℂ] OpticalAxialCoefficients,
      ‖T‖ ≤ ∑' j, e j ∧ ∀ f n, T f n = ∑' m, K n m*f m := by
  let A (n j : ℤ) := K n (n-j)
  let T (j : ℤ) := boundedFourierShift j (fun n => A n j) (e j) (he j) (fun n => hK n j)
  have h := summable_fourierShiftArray A e he hK hS
  refine ⟨∑' j, T j,h.2,fun f n => ?_⟩
  exact (fourierShiftArray_apply A e he hK hS f n).trans
    ((axialLagReflect n).tsum_eq (fun m => K n m*f m))

end PeriodicAcoustic.Class71

