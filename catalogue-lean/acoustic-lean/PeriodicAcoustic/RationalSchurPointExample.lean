import PeriodicAcoustic.RationalSchurPoint

/-! A fresh executable Schur certificate with one retained mode. The
tensor has a transverse cosine in the first diagonal entry. -/

open UnitAddTorus Matrix
open scoped Matrix BigOperators

namespace PeriodicAcoustic.RationalSchurPointExample

attribute [local instance] circleHaarMeasureSpace

/-- The Fourier label of the transverse modulation. -/
def transverseFrequency : Index := fun j => if j = 1 then 1 else 0

/-- The physical tensor is diagonal with first entry
`1 + (1/5) cos (2π x₂)` and with the other entries equal to one. -/
def tensor : RationalTrigTensor where
  frequencies := {transverseFrequency}
  background i j := if i = j then 1 else 0
  amplitude _ i j := if i = 0 ∧ j = 0 then QuadraticAlgebra.C (1 / 10 : ℚ) else 0
  background_symm i j := by simp [eq_comm]
  amplitude_symm _ _ i j := by simp [and_comm]

def retained : Finset Index := {0}

def zeroPhase : Fin 3 → GaussianRat := fun _ => 0

/-- No exterior trial corrections are needed at the zero phase. -/
def trial : RationalTrigTensor.SchurTrial retained (∅ : Finset Index) where
  right := 0
  left := 0

private def diagonalWitness (bound pivot : ℚ) : GaussianGramWitness retained where
  bound := bound
  factor := ⟨1, 1, fun _ => pivot⟩

private def residualWitness : GaussianGramWitness retained := diagonalWitness 0 0

private def effectiveWitness : GaussianGramWitness retained := diagonalWitness (1 / 2) 0

private def zeroMarginWitness : GaussianGramWitness retained := diagonalWitness 0 (1 / 4)

/-- Both residuals vanish, and the one retained trial eigenvalue has
absolute value one half in dimensionless energy units. -/
def witness : RationalTrigTensor.SchurPointWitness retained where
  cubeRadius := 0
  phaseBound := 0
  right := residualWitness
  left := residualWitness
  effective := effectiveWitness

/-- Keep the same trials and exterior floor and set the effective lower
bound to zero. Its Gram test still passes, but the margin is no longer strict. -/
def rejectingWitness : RationalTrigTensor.SchurPointWitness retained :=
  {witness with effective := zeroMarginWitness}

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
theorem point_passes :
    tensor.schurPointPasses zeroPhase (4 / 5) (6 / 5) (1 / 2) (1 / 2) trial witness = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
theorem zero_margin_rejected :
    tensor.schurPointPasses zeroPhase (4 / 5) (6 / 5) (1 / 2) (1 / 2) trial rejectingWitness = false := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
/-- In the rejecting case the effective Gram check still succeeds. -/
theorem rejecting_effective_passes :
    rejectingWitness.effective.passesLower (tensor.trialSchurMatrix zeroPhase (1 / 2) trial)
      (fun _ => 1) (fun _ => 1) = true := by
  decide +kernel

/-- The retained Schur matrix consists of the energy shift on the zero mode. -/
theorem trialSchurMatrix_eq :
    tensor.trialSchurMatrix zeroPhase (1 / 2) trial = (fun _ _ => QuadraticAlgebra.C (-1 / 2 : ℚ)) := by
  apply Matrix.ext
  intro n m
  let o : retained := ⟨0, by simp [retained]⟩
  have hn : n = o := Subtype.ext (Finset.mem_singleton.mp n.property)
  have hm : m = o := Subtype.ext (Finset.mem_singleton.mp m.property)
  rw [hn, hm, QuadraticAlgebra.ext_iff]
  decide +kernel

/-- The retained example uses a genuinely modulated entry of the tensor. -/
theorem tensor_first_diagonal (x : Cell) :
    tensor.toTrig.field x 0 0 = 1 + (1 / 5 : ℝ) * (mFourier transverseFrequency x).re := by
  norm_num [tensor, RationalTrigTensor.toTrig, TrigTensor.field, Complex.mul_re]
  ring

private theorem character_re_bounds (x : Cell) :
    -1 ≤ (mFourier transverseFrequency x).re ∧ (mFourier transverseFrequency x).re ≤ 1 := by
  have hnorm := ((mFourier transverseFrequency).norm_coe_le_norm x).trans_eq mFourier_norm
  exact abs_le.mp ((Complex.abs_re_le_norm _).trans hnorm)

theorem tensor_elliptic : RealElliptic tensor.toTrig.field ((4 / 5 : ℚ) : ℝ) := by
  intro x v
  have hx := (character_re_bounds x).1
  simp [tensor, RationalTrigTensor.toTrig, TrigTensor.field, Fin.sum_univ_three, Complex.mul_re]
  norm_num
  nlinarith [mul_nonneg (show 0 ≤ 1 + (mFourier transverseFrequency x).re by linarith)
    (sq_nonneg (v 0)), sq_nonneg (v 1), sq_nonneg (v 2)]

theorem tensor_upper (x : Cell) (v : Phase) :
    (∑ i, ∑ j, tensor.toTrig.field x i j * (v i * v j)) ≤ ((6 / 5 : ℚ) : ℝ) * (∑ i, v i ^ 2) := by
  have hx := (character_re_bounds x).2
  simp [tensor, RationalTrigTensor.toTrig, TrigTensor.field, Fin.sum_univ_three, Complex.mul_re]
  norm_num
  nlinarith [mul_nonneg (show 0 ≤ 1 - (mFourier transverseFrequency x).re by linarith)
    (sq_nonneg (v 0)), sq_nonneg (v 1), sq_nonneg (v 2)]

/-- The passing finite certificate rules out a flat band at this example's
physical energy. -/
theorem not_flat_at_half_energy_unit : ¬ Flat tensor.toTrig.field (fourierEnergyUnit / 2) := by
  have h := tensor.not_flat_of_schurPointPasses zeroPhase (4 / 5) (6 / 5) (1 / 2) (1 / 2) trial witness
    (by simp) tensor_elliptic tensor_upper point_passes
  convert h using 1
  norm_num [div_eq_mul_inv]

end PeriodicAcoustic.RationalSchurPointExample
