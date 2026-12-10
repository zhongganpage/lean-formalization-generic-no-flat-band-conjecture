import PeriodicAcoustic.Class70LayeredShapeAlgebra

/-! The positive layered reference gives a positive transverse Schur
shape after normalizing its axial entry. -/

noncomputable section

open Matrix
open scoped BigOperators

namespace PeriodicAcoustic.Class70

open Class60

def layeredVector (t : ℝ) (y : Fin 2 → ℝ) : Fin 3 → ℝ := Fin.cases t y

theorem layeredBlock_quadratic (a t : ℝ) (v y : Fin 2 → ℝ)
    (G : Fin 2 → Fin 2 → ℝ) :
    (∑ i, ∑ j, layeredBlock a v G i j * (layeredVector t y i * layeredVector t y j)) =
      a*t^2 + 2*t*(∑ i, v i*y i) + transverseBilinear G y y := by
  unfold transverseBilinear
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,layeredBlock,layeredVector,Fin.cases_zero,
    Fin.cases_succ,show (Fin.succ (0 : Fin 1)) = 1 from rfl]
  ring

theorem transverseSchurShape_quadratic (a : ℝ) (v y : Fin 2 → ℝ)
    (G : Fin 2 → Fin 2 → ℝ) (ha : a ≠ 0) :
    transverseBilinear (transverseSchurShape a v G) y y =
      (transverseBilinear G y y-(∑ i, v i*y i)^2/a)/a := by
  unfold transverseSchurShape transverseBilinear
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,show (Fin.succ (0 : Fin 1)) = 1 from rfl]
  field_simp [ha]
  ring

theorem transverseSchurShape_positive (a : ℝ) (v : Fin 2 → ℝ)
    (G : Fin 2 → Fin 2 → ℝ) (ha : 0 < a)
    (hB : ∀ x : Fin 3 → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, layeredBlock a v G i j * (x i*x j))
    (y : Fin 2 → ℝ) (hy : y ≠ 0) :
    0 < transverseBilinear (transverseSchurShape a v G) y y := by
  let s := ∑ i, v i*y i
  let t := -s/a
  have hvec : layeredVector t y ≠ (0 : Fin 3 → ℝ) := by
    intro h
    apply hy
    funext j
    exact congrFun h j.succ
  have hp := hB (layeredVector t y) hvec
  rw [layeredBlock_quadratic] at hp
  have he : a*t^2+2*t*s+transverseBilinear G y y =
      transverseBilinear G y y-s^2/a := by
    dsimp only [t]
    field_simp [ha.ne']
    ring
  change 0 < a*t^2+2*t*s+transverseBilinear G y y at hp
  rw [he] at hp
  rw [transverseSchurShape_quadratic a v y G ha.ne']
  exact div_pos hp ha

end PeriodicAcoustic.Class70
