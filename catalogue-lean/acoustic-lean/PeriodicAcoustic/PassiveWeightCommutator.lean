import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Tactic

/-! Product rule for the local-weight commutator in the periodic divergence pencil. -/

open scoped BigOperators

namespace PeriodicAcoustic.SignedWeightObstruction

variable {ι R : Type*} [Fintype ι] [CommRing R] [Algebra ℂ R]

/-- The momentum derivation with a constant Bloch shift. -/
def shiftedDerivation (D : Derivation ℂ R R) (k : ℂ) (u : R) : R :=
  D u + algebraMap ℂ R k * u

private theorem shiftedDerivation_mul (D : Derivation ℂ R R) (k : ℂ) (μ u : R) :
    shiftedDerivation D k (μ * u) = μ * shiftedDerivation D k u + D μ * u := by
  rw [shiftedDerivation, D.leibniz]
  simp only [smul_eq_mul, shiftedDerivation]
  ring

private theorem shiftedDerivation_add (D : Derivation ℂ R R) (k : ℂ) (u v : R) :
    shiftedDerivation D k (u + v) = shiftedDerivation D k u + shiftedDerivation D k v := by
  simp only [shiftedDerivation, map_add]
  ring

def momentumFlux (A : Matrix ι ι R) (D : ι → Derivation ℂ R R) (k : ι → ℂ) (i : ι) (u : R) : R :=
  ∑ j, A i j * shiftedDerivation (D j) (k j) u

def strongPencil (A : Matrix ι ι R) (D : ι → Derivation ℂ R R) (k : ι → ℂ) (v u : R) : R :=
  (∑ i, shiftedDerivation (D i) (k i) (momentumFlux A D k i u)) + v * u

/-- The commutator has first-order term `-2i μ_z (A(D+k)u)_z` and an
explicit zeroth-order divergence term. `D` uses the momentum convention. -/
theorem passive_weight_commutator (A : Matrix ι ι R) (hA : ∀ i j, A i j = A j i)
    (D : ι → Derivation ℂ R R) (k : ι → ℂ) (z : ι) (μ μz v u : R)
    (hμ : ∀ i ≠ z, D i μ = 0) (hμz : D z μ = algebraMap ℂ R (-Complex.I) * μz) :
    strongPencil A D k v (μ * u) - μ * strongPencil A D k v u =
      algebraMap ℂ R (-2 * Complex.I) * μz * momentumFlux A D k z u +
        (∑ i, D i (A i z * D z μ)) * u := by
  classical
  have hf (i : ι) : momentumFlux A D k i (μ * u) =
      μ * momentumFlux A D k i u + A i z * D z μ * u := by
    unfold momentumFlux
    simp_rw [shiftedDerivation_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    have he : (∑ j, A i j * (μ * shiftedDerivation (D j) (k j) u)) =
        ∑ j, μ * (A i j * shiftedDerivation (D j) (k j) u) := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hlast : (∑ j, A i j * ((D j) μ * u)) = A i z * ((D z) μ * u) := by
      refine Finset.sum_eq_single_of_mem z (Finset.mem_univ z) ?_
      intro j _ hj
      simp [hμ j hj]
    rw [he, hlast]
    ring
  have hRow (i : ι) : shiftedDerivation (D i) (k i) (momentumFlux A D k i (μ * u)) =
      μ * shiftedDerivation (D i) (k i) (momentumFlux A D k i u) +
        (D i μ * momentumFlux A D k i u + A i z * D z μ * shiftedDerivation (D i) (k i) u) +
        D i (A i z * D z μ) * u := by
    rw [hf, shiftedDerivation_add, shiftedDerivation_mul, shiftedDerivation_mul]
    ring
  have h₁ : (∑ i, D i μ * momentumFlux A D k i u) = D z μ * momentumFlux A D k z u := by
    rw [Finset.sum_eq_single z]
    · intro i _ hi
      simp [hμ i hi]
    · simp
  have h₂ : (∑ i, A i z * D z μ * shiftedDerivation (D i) (k i) u) =
      D z μ * momentumFlux A D k z u := by
    rw [momentumFlux, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hA i z]
    ring
  unfold strongPencil
  simp_rw [hRow, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, h₁, h₂, ← Finset.sum_mul]
  rw [hμz, show -2 * Complex.I = (2 : ℂ) * (-Complex.I) by ring, map_mul, map_ofNat]
  ring

end PeriodicAcoustic.SignedWeightObstruction

