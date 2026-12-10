import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Tactic

/-! Divergence product rules in the angular Bloch gauge. -/

namespace PeriodicAcoustic.AngularBlocks

open Matrix
open scoped BigOperators

variable {R : Type*} [CommRing R] [Algebra ℂ R]

def gaugedDerivative (D : Derivation ℂ R R) (k : ℂ) : Module.End ℂ R :=
  D.toLinearMap + k • 1

def potentialMultiplication (U : R) : Module.End ℂ R where
  toFun := (U * ·)
  map_add' x y := mul_add U x y
  map_smul' c x := by simp [Algebra.smul_def, mul_left_comm]

def constantAngularKinetic (K : Matrix (Fin 2) (Fin 2) ℂ)
    (P : Fin 2 → Module.End ℂ R) : Module.End ℂ R :=
  K 0 0 • (P 0 * P 0) + K 0 1 • (P 0 * P 1) +
  K 1 0 • (P 1 * P 0) + K 1 1 • (P 1 * P 1)

private theorem gauged_apply (D : Derivation ℂ R R) (k : ℂ) (u : R) :
    gaugedDerivative D k u = D u + algebraMap ℂ R k * u := by
  simp [gaugedDerivative, Algebra.smul_def]

theorem gauged_derivatives_commute (D₁ D₂ : Derivation ℂ R R) (k₁ k₂ : ℂ)
    (hD : ∀ u, D₁ (D₂ u) = D₂ (D₁ u)) :
    Commute (gaugedDerivative D₁ k₁) (gaugedDerivative D₂ k₂) := by
  change gaugedDerivative D₁ k₁ * gaugedDerivative D₂ k₂ =
    gaugedDerivative D₂ k₂ * gaugedDerivative D₁ k₁
  ext u
  simp only [Module.End.mul_apply, gauged_apply, map_add, Derivation.leibniz, Derivation.map_algebraMap,
    smul_eq_mul, mul_zero, add_zero, hD]
  ring

private theorem gauged_mul (D : Derivation ℂ R R) (k : ℂ) (U u : R) :
    gaugedDerivative D k (U * u) = U * gaugedDerivative D k u + D U * u := by
  rw [gauged_apply, gauged_apply, Derivation.leibniz]
  simp only [smul_eq_mul]
  ring

private theorem kinetic_pair (P : Fin 2 → Module.End ℂ R) (hP : ∀ i j, Commute (P i) (P j))
    (K L : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (constantAngularKinetic K P) (constantAngularKinetic L P) := by
  unfold constantAngularKinetic
  have h (i j a b : Fin 2) : Commute (K i j • (P i * P j)) (L a b • (P a * P b)) :=
    (((hP i a).mul_right (hP i b)).mul_left ((hP j a).mul_right (hP j b))).smul_left _ |>.smul_right _
  repeat first | apply Commute.add_left | apply Commute.add_right | exact h _ _ _ _

def constantPotentialFlux (K : Matrix (Fin 2) (Fin 2) ℂ) (D : Fin 2 → Derivation ℂ R R)
    (U : R) (i : Fin 2) : R := K i 0 • D 0 U + K i 1 • D 1 U

private theorem kinetic_potential_commutator
    (K : Matrix (Fin 2) (Fin 2) ℂ) (hK : K.IsSymm) (D : Fin 2 → Derivation ℂ R R)
    (k : Fin 2 → ℂ) (U u : R) :
    let P := fun i => gaugedDerivative (D i) (k i)
    constantAngularKinetic K P (U * u) - U * constantAngularKinetic K P u =
      2 * (constantPotentialFlux K D U 0 * P 0 u + constantPotentialFlux K D U 1 * P 1 u) +
        (D 0 (constantPotentialFlux K D U 0) + D 1 (constantPotentialFlux K D U 1)) * u := by
  intro P
  have hh (i j : Fin 2) : P i (P j (U * u)) =
      U * P i (P j u) + D i U * P j u + D j U * P i u + D i (D j U) * u := by
    simp only [P, gauged_mul, map_add]
    ring
  have hs : K 1 0 = K 0 1 := hK.apply 0 1
  simp only [constantAngularKinetic, LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply,
    hh, constantPotentialFlux, map_add, hs]
  simp only [Algebra.smul_def]
  simp only [Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul, mul_zero, add_zero]
  ring

/-- The constant principal terms commute. The crossed gradient equality
cancels both the first-order and zeroth-order mixed commutators. -/
theorem flat_gauged_quantizations_commute
    (K L : Matrix (Fin 2) (Fin 2) ℂ) (hK : K.IsSymm) (hL : L.IsSymm)
    (D : Fin 2 → Derivation ℂ R R) (hD : ∀ i j u, D i (D j u) = D j (D i u))
    (k : Fin 2 → ℂ) (U V : R) (E : ℂ)
    (hFlux : constantPotentialFlux K D V = constantPotentialFlux L D U) :
    let P := fun i => gaugedDerivative (D i) (k i)
    Commute (constantAngularKinetic K P - E • potentialMultiplication U)
      (constantAngularKinetic L P - E • potentialMultiplication V) := by
  intro P
  let K₀ := constantAngularKinetic K P
  let L₀ := constantAngularKinetic L P
  let M := potentialMultiplication U
  let N := potentialMultiplication V
  have hKin : K₀ * L₀ = L₀ * K₀ :=
    (kinetic_pair P (fun i j => gauged_derivatives_commute _ _ _ _ (hD i j)) K L).eq
  have hPot : M * N = N * M := by
    ext x
    change U * (V * x) = V * (U * x)
    ring
  have hMixed : K₀ * N - N * K₀ = L₀ * M - M * L₀ := by
    ext u
    change K₀ (V * u) - V * K₀ u = L₀ (U * u) - U * L₀ u
    rw [kinetic_potential_commutator K hK D k V, kinetic_potential_commutator L hL D k U,
      hFlux]
  change (K₀ - E • M) * (L₀ - E • N) = (L₀ - E • N) * (K₀ - E • M)
  apply sub_eq_zero.mp
  calc
    _ = (K₀ * L₀ - L₀ * K₀) -
        E • ((K₀ * N - N * K₀) - (L₀ * M - M * L₀)) +
        (E * E) • (M * N - N * M) := by
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub]
      abel
    _ = 0 := by rw [hKin, hPot, hMixed]; simp

end PeriodicAcoustic.AngularBlocks

