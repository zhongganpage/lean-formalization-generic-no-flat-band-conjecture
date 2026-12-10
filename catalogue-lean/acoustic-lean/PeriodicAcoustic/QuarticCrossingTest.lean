import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! The quartic test on a three-state zero-diagonal Schur surface. -/

noncomputable section

open Filter Set
open scoped ComplexConjugate Topology

namespace PeriodicAcoustic.Remark154

def tripleZeroSurface (h : Fin 2 → ℂ) (D : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, conj (h 0), conj (h 1); h 0, D 0 0, D 0 1; h 1, D 1 0, D 1 1]

/-- This is `w* D w` for `w = (-conj h₁, conj h₀)`. -/
def transverseProbe (h : Fin 2 → ℂ) (D : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  h 1 * D 0 0 * conj (h 1) - h 1 * D 0 1 * conj (h 0) -
    h 0 * D 1 0 * conj (h 1) + h 0 * D 1 1 * conj (h 0)

theorem tripleZeroSurface_det (h : Fin 2 → ℂ) (D : Matrix (Fin 2) (Fin 2) ℂ) :
    (tripleZeroSurface h D).det = -transverseProbe h D := by
  rw [tripleZeroSurface, Matrix.det_fin_three]
  simp [transverseProbe]
  ring

theorem transverseProbe_rescale (s : ℝ) (h : Fin 2 → ℂ) (D : Matrix (Fin 2) (Fin 2) ℂ) :
    transverseProbe (fun i => (s : ℂ)*h i) (fun i j => (s : ℂ)^2*D i j) =
      (s : ℂ)^4 * transverseProbe h D := by
  simp only [transverseProbe, map_mul, Complex.conj_ofReal]
  ring

/-- A nonzero normalized quartic coefficient gives invertibility at every sufficiently
small nonzero point of the chosen ray on the zero surface. -/
theorem eventually_det_ne_zero_of_transverseProbe
    (h : ℝ → Fin 2 → ℂ) (D : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (a : Fin 2 → ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ)
    (hh : ∀ i, Tendsto (fun s => h s i / (s : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝 (a i)))
    (hD : ∀ i j, Tendsto (fun s => D s i j / (s : ℂ)^2) (𝓝[≠] (0 : ℝ)) (𝓝 (B i j)))
    (hcoef : transverseProbe a B ≠ 0) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), (tripleZeroSurface (h s) (D s)).det ≠ 0 := by
  let g (s : ℝ) (i : Fin 2) := h s i / (s : ℂ)
  let A (s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := fun i j => D s i j / (s : ℂ)^2
  have hconj (i : Fin 2) : Tendsto (fun s => conj (g s i)) (𝓝[≠] (0 : ℝ)) (𝓝 (conj (a i))) :=
    Complex.continuous_conj.continuousAt.tendsto.comp (hh i)
  have hlimit : Tendsto (fun s => transverseProbe (g s) (A s)) (𝓝[≠] (0 : ℝ))
      (𝓝 (transverseProbe a B)) := by
    exact ((((hh 1).mul (hD 0 0)).mul (hconj 1)).sub (((hh 1).mul (hD 0 1)).mul (hconj 0))).sub
      (((hh 0).mul (hD 1 0)).mul (hconj 1)) |>.add (((hh 0).mul (hD 1 1)).mul (hconj 0))
  filter_upwards [hlimit.eventually_ne hcoef, self_mem_nhdsWithin] with s hs hne
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mem_compl_singleton_iff.mp hne)
  have hg : h s = fun i => (s : ℂ) * g s i := by
    funext i
    exact (mul_div_cancel₀ _ hsc).symm
  have hA : D s = (fun i j => (s : ℂ)^2 * A s i j : Matrix (Fin 2) (Fin 2) ℂ) := by
    funext i j
    exact (mul_div_cancel₀ _ (pow_ne_zero _ hsc)).symm
  rw [tripleZeroSurface_det, hg, hA, transverseProbe_rescale, neg_ne_zero]
  exact mul_ne_zero (pow_ne_zero _ hsc) hs


end PeriodicAcoustic.Remark154
