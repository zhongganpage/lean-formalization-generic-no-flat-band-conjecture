import PeriodicAcoustic.Class59SignedComparison

/-! Assemble the three Class 59 error estimates from the actual pair
majorant products. The estimates of the physical terms remain explicit
hypotheses. -/

open Matrix
open scoped BigOperators Matrix

namespace PeriodicAcoustic.Class59

noncomputable section

private def realEntries {ι κ : Type*} (M : Matrix ι κ ℚ) : Matrix ι κ ℝ :=
  M.map (Rat.castHom ℝ)

private theorem realEntries_mul {ι κ η : Type*} [Fintype κ]
    (A : Matrix ι κ ℚ) (B : Matrix κ η ℚ) :
    realEntries (A * B) = realEntries A * realEntries B := Matrix.map_mul

private theorem quadratic_eq_dotProduct {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (z : ι → ℝ) :
    (∑ i, ∑ j, A i j * z i * z j) = z ⬝ᵥ (A *ᵥ z) := by
  simp only [dotProduct, Matrix.mulVec]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The axial row equation gives this right-hand side for the four
retained reflected pairs. -/
def pairRowBound (z : Fin 6 → ℝ) : Fin 4 → ℝ := realEntries B *ᵥ z

/-- Before division by the detuning or disk width, each directional
charge pairs the retained norms with the actual product J_q B. -/
def crossPair (q : Fin 5) (z : Fin 6 → ℝ) : ℝ :=
  (fun i : Fin 4 => z (i.castAdd 2)) ⬝ᵥ (realEntries (J q) *ᵥ pairRowBound z)

def lowDiskPairCost (z : Fin 6 → ℝ) : ℝ :=
  (∑ i : Fin 4, (lowDiskWeight i : ℝ) * pairRowBound z i ^ 2) / (diskWidth : ℝ)^2

private theorem extend_head (A : Matrix (Fin 4) (Fin 6) ℚ) (i : Fin 4) (j : Fin 6) :
    extend A (i.castAdd 2) j = A i j := by
  have hi : (i.castAdd 2).val < 4 := i.isLt
  rw [extend, dite_eq_left hi]
  exact congrArg (fun k : Fin 4 => A k j) (Fin.ext rfl)

private theorem extend_tail (A : Matrix (Fin 4) (Fin 6) ℚ) (i : Fin 2) (j : Fin 6) :
    extend A (i.natAdd 4) j = 0 := by
  rw [extend, dite_eq_right (by change ¬4 + i.val < 4; omega)]

theorem symPairForm_eq_crossPair (q : Fin 5) (z : Fin 6 → ℝ) :
    (∑ i, ∑ j, (C q i j : ℝ) * z i * z j) = crossPair q z := by
  let A := J q * B
  let f := fun i j => (extend A i j : ℝ) * z i * z j
  have hC (i j : Fin 6) : (C q i j : ℝ) * z i * z j = (f i j + f j i)/2 := by
    unfold C
    dsimp [f, A]
    push_cast
    ring
  simp_rw [hC]
  have hs : (∑ i, ∑ j, (f i j + f j i)/2) = ∑ i, ∑ j, f i j := by
    simp only [add_div, Finset.sum_add_distrib, ← Finset.sum_div]
    rw [Finset.sum_comm (f := fun i j => f j i)]
    ring
  rw [hs]
  change (∑ i : Fin (4+2), ∑ j, (extend A i j : ℝ) * z i * z j) = _
  rw [Fin.sum_univ_add]
  simp only [extend_head, extend_tail, Rat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
  calc
    _ = (fun i : Fin 4 => z (i.castAdd 2)) ⬝ᵥ (realEntries A *ᵥ z) := by
      simp only [dotProduct, Matrix.mulVec, realEntries, Matrix.map_apply]
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        change (A i j : ℝ) * z (i.castAdd 2) * z j =
          z (i.castAdd 2) * ((A i j : ℝ) * z j)
        ring
    _ = _ := by
      unfold crossPair pairRowBound
      rw [show A = J q * B from rfl, realEntries_mul, Matrix.mulVec_mulVec]

private theorem realEntries_diagonal (a : Fin 4 → ℚ) :
    realEntries (diagonal a) = diagonal (fun i => (a i : ℝ)) := by
  ext i j
  by_cases h : i = j <;> simp [realEntries, h]

private theorem gramPairForm_eq (z : Fin 6 → ℝ) :
    (∑ i, ∑ j, ((Bᵀ * diagonal lowDiskWeight * B) i j : ℝ) * z i * z j) =
      ∑ i : Fin 4, (lowDiskWeight i : ℝ) * pairRowBound z i ^ 2 := by
  change (∑ i, ∑ j, realEntries (Bᵀ * diagonal lowDiskWeight * B) i j * z i * z j) = _
  rw [quadratic_eq_dotProduct, realEntries_mul, realEntries_mul, realEntries_diagonal,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  change z ⬝ᵥ ((realEntries B)ᵀ *ᵥ
    (diagonal (fun i => (lowDiskWeight i : ℝ)) *ᵥ pairRowBound z)) = _
  rw [Matrix.dotProduct_transpose_mulVec]
  change ((diagonal (fun i => (lowDiskWeight i : ℝ)) *ᵥ pairRowBound z) ⬝ᵥ pairRowBound z) = _
  simp only [dotProduct, Matrix.mulVec_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  ring

private def directionWeight (q : Fin 5) : ℝ :=
  (detuningThreshold q : ℝ)⁻¹ + (diskWidth : ℝ)⁻¹

private theorem errorForm_eq_pairCosts (z : Fin 6 → ℝ) :
    errorForm z = 2 * (∑ q, crossPair q z * directionWeight q) + lowDiskPairCost z := by
  have hR (i j : Fin 6) :
      (R i j : ℝ) = 2 * (∑ q, (C q i j : ℝ) * directionWeight q) +
        ((Bᵀ * diagonal lowDiskWeight * B) i j : ℝ) / (diskWidth : ℝ)^2 := by
    unfold R directionWeight
    push_cast
    rfl
  have hCross :
      (∑ i : Fin 6, ∑ j : Fin 6, (2 * ∑ q, (C q i j : ℝ) * directionWeight q) * z i * z j) =
        2 * (∑ q, crossPair q z * directionWeight q) := by
    let f := fun (i j : Fin 6) (q : Fin 5) =>
      (2 * ((C q i j : ℝ) * directionWeight q)) * z i * z j
    calc
      _ = ∑ i, ∑ j, ∑ q, f i j q := by simp only [f, Finset.mul_sum, Finset.sum_mul]
      _ = ∑ i, ∑ q, ∑ j, f i j q := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ q, ∑ i, ∑ j, f i j q := Finset.sum_comm
      _ = _ := by
        simp_rw [← symPairForm_eq_crossPair, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by dsimp [f]; ring
  have hLow :
      (∑ i : Fin 6, ∑ j : Fin 6,
        (((Bᵀ * diagonal lowDiskWeight * B) i j : ℝ) / (diskWidth : ℝ)^2) * z i * z j) =
        lowDiskPairCost z := by
    unfold lowDiskPairCost
    rw [← gramPairForm_eq]
    simp only [← Finset.sum_div, div_mul_eq_mul_div]
  simp only [errorForm, hR, add_mul, Finset.sum_add_distrib, hCross, hLow]

theorem errorForm_eq_threeCosts (z : Fin 6 → ℝ) :
    errorForm z = 2 * (∑ q, crossPair q z / (detuningThreshold q : ℝ)) +
      2 * (∑ q, crossPair q z / (diskWidth : ℝ)) + lowDiskPairCost z := by
  rw [errorForm_eq_pairCosts]
  simp only [directionWeight, mul_add, Finset.sum_add_distrib, div_eq_mul_inv]

/-- Exact scalar assembly of the separate physical error estimates. -/
theorem pairNorms_and_tail_eq_zero_of_costs {z : Fin 6 → ℝ}
    {tail signed offComponent highLow lowLow : ℝ}
    (htail : 0 ≤ tail) (hsigned : signed = 0)
    (hPhysical : gapForm z + tail - offComponent - highLow - lowLow ≤ signed)
    (hoff : offComponent ≤ 2 * ∑ q, crossPair q z / (detuningThreshold q : ℝ))
    (hmix : highLow ≤ 2 * ∑ q, crossPair q z / (diskWidth : ℝ))
    (hlow : lowLow ≤ lowDiskPairCost z) :
    z = 0 ∧ tail = 0 := by
  apply pairNorms_and_tail_eq_zero htail hsigned
  rw [errorForm_eq_threeCosts]
  linarith only [hPhysical, hoff, hmix, hlow]

end
end PeriodicAcoustic.Class59
