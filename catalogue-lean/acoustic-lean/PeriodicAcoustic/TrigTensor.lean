import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Tactic.Ring

/-! Real symmetric three-dimensional conductivities specified by finitely
many pairs of conjugate Fourier coefficients. The support may contain redundant
representatives: their contributions are added. -/

open scoped BigOperators ComplexConjugate
open UnitAddTorus

namespace PeriodicAcoustic

structure TrigTensor where
  frequencies : Finset (Fin 3 → ℤ)
  background : Fin 3 → Fin 3 → ℝ
  amplitude : (Fin 3 → ℤ) → Fin 3 → Fin 3 → ℂ
  background_symm : ∀ i j, background i j = background j i
  amplitude_symm : ∀ g ∈ frequencies, ∀ i j, amplitude g i j = amplitude g j i

namespace TrigTensor

/-- Real physical entries on the unit torus. A single stored coefficient
`b` at `g` contributes both `b χ_g` and its complex conjugate. -/
noncomputable def field (A : TrigTensor) (x : UnitAddTorus (Fin 3)) (i j : Fin 3) : ℝ :=
  A.background i j + ∑ g ∈ A.frequencies, 2 * (A.amplitude g i j * mFourier g x).re

theorem field_symmetric (A : TrigTensor) (x : UnitAddTorus (Fin 3)) (i j : Fin 3) :
    A.field x i j = A.field x j i := by
  unfold field
  rw [A.background_symm i j]
  congr 1
  exact Finset.sum_congr rfl fun g hg => by rw [A.amplitude_symm g hg i j]

theorem field_continuous (A : TrigTensor) (i j : Fin 3) :
    Continuous (fun x => A.field x i j) := by
  unfold field
  fun_prop

/-- The exact shifts produced when one material entry multiplies a single
Fourier mode. Both signs and every returning mode are included. -/
theorem field_mul_mode (A : TrigTensor) (i j : Fin 3)
    (n : Fin 3 → ℤ) (x : UnitAddTorus (Fin 3)) :
    (A.field x i j : ℂ) * mFourier n x =
      (A.background i j : ℂ) * mFourier n x +
        ∑ g ∈ A.frequencies,
          (A.amplitude g i j * mFourier (g + n) x +
            conj (A.amplitude g i j) * mFourier (-g + n) x) := by
  unfold field
  push_cast
  rw [add_mul, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  rw [mFourier_add, mFourier_add, mFourier_neg, Complex.re_eq_add_conj, map_mul]
  ring

end TrigTensor
end PeriodicAcoustic
