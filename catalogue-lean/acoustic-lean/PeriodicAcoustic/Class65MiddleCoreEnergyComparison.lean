import PeriodicAcoustic.Class65MiddleExteriorHilbert
import PeriodicAcoustic.Class65MiddleWeightedGram

/-! Exact midpoint identity for the source lower matrix and the energy
variation on the whole closed row. -/

noncomputable section

open Matrix
open scoped BigOperators Matrix

namespace PeriodicAcoustic.Class65.MiddleWindowRow

open PeriodicAcoustic.Class63 PeriodicAcoustic.Class59

theorem coreDiagonalCorrection_cast (r : MiddleWindowRow) (I : LiftRow × TransverseIndex) :
    (r.coreDiagonalCorrection I : ℝ) =
      (rotatedLiftFreeSign I.1 : ℝ) *
        (r.kineticEnergy I.2-(r.lowerEnergy+r.upperEnergy)/2) -
      (r.upperEnergy-r.lowerEnergy)/2 := by
  calc
    _ = (rotatedLiftFreeSign I.1 : ℝ) *
          ((r.kineticNumerator I.2 : ℝ)/64-(r.midpointNumerator : ℝ)/12800) -
          (r.radiusNumerator : ℝ)/12800 := by
      unfold coreDiagonalCorrection
      push_cast
      ring
    _ = _ := by rw [kineticNumerator_cast,midpointNumerator_cast,radiusNumerator_cast]

/-- The archived matrix is the exact midpoint core minus the interval
radius and the weighted exterior Gram. -/
theorem annulusLowerMatrix_eq_midpoint (r : MiddleWindowRow) (F : Finset TransverseIndex) :
    r.annulusLowerMatrix F =
      r.exteriorMatrix ((r.lowerEnergy+r.upperEnergy)/2) F -
      Matrix.diagonal (fun _ => (((r.upperEnergy-r.lowerEnergy)/2 : ℝ) : ℂ)) -
      annulusExteriorWeightedGram r F := by
  ext I J
  change (r.annulusLowerEntry F I J).toComplex = _
  simp only [annulusLowerEntry,map_sub,map_add,
    Matrix.sub_apply,annulusExteriorWeightedGram_apply,exteriorMatrix]
  by_cases h : I = J
  · subst J
    simp only [ite_true,Matrix.diagonal_apply_eq,GaussianRat.toComplex_real,← Complex.ofReal_ratCast,
      coreDiagonalCorrection_cast,Complex.ofReal_sub]
    ring
  · simp [h]

theorem exteriorMatrix_sub_midpoint (r : MiddleWindowRow) (e : ℝ) (F : Finset TransverseIndex) :
    r.exteriorMatrix e F-r.exteriorMatrix ((r.lowerEnergy+r.upperEnergy)/2) F =
      Matrix.diagonal (fun I : AnnulusCoreIndex F => (((rotatedLiftFreeSign I.1 : ℝ)*
        ((r.lowerEnergy+r.upperEnergy)/2-e) : ℝ) : ℂ)) := by
  ext I J
  by_cases h : I = J
  · subst J
    simp only [Matrix.sub_apply,exteriorMatrix,ite_true,Matrix.diagonal_apply_eq,Complex.ofReal_sub,
      Complex.ofReal_mul]
    ring
  · simp [exteriorMatrix,h]

theorem abs_midpoint_sub_le_radius (r : MiddleWindowRow) (e : ℝ) (he : e ∈ r.energies) :
    |(r.lowerEnergy+r.upperEnergy)/2-e| ≤ (r.upperEnergy-r.lowerEnergy)/2 := by
  obtain ⟨hl,hu⟩ := he
  change r.lowerEnergy ≤ e at hl
  change e ≤ r.upperEnergy at hu
  exact abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩

theorem norm_exteriorOperator_sub_midpoint_le_radius (r : MiddleWindowRow) (e : ℝ)
    (F : Finset TransverseIndex) (he : e ∈ r.energies) :
    ‖r.exteriorOperator e F-r.exteriorOperator ((r.lowerEnergy+r.upperEnergy)/2) F‖ ≤
      (r.upperEnergy-r.lowerEnergy)/2 := by
  let z := (r.lowerEnergy+r.upperEnergy)/2-e
  let a := (r.upperEnergy-r.lowerEnergy)/2
  have hz : |z| ≤ a := r.abs_midpoint_sub_le_radius e he
  have ha : 0 ≤ a := (abs_nonneg z).trans hz
  apply ContinuousLinearMap.opNorm_le_bound _ ha
  intro x
  let y := (r.exteriorOperator e F-r.exteriorOperator ((r.lowerEnergy+r.upperEnergy)/2) F) x
  have hy (i : AnnulusCoreIndex F) : y i =
      (((rotatedLiftFreeSign i.1 : ℝ)*z : ℝ) : ℂ)*x i := by
    change (((r.exteriorMatrix e F) *ᵥ x.ofLp) i -
      ((r.exteriorMatrix ((r.lowerEnergy+r.upperEnergy)/2) F) *ᵥ x.ofLp) i) = _
    rw [← Pi.sub_apply,← Matrix.sub_mulVec,r.exteriorMatrix_sub_midpoint,Matrix.mulVec_diagonal]
  have hSq : ‖y‖^2 ≤ (a*‖x‖)^2 := by
    rw [PiLp.norm_sq_eq_of_L2,mul_pow,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [hy,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,mul_pow]
    have hi : |(rotatedLiftFreeSign i.1 : ℝ)| = 1 := by
      unfold rotatedLiftFreeSign
      split <;> norm_num
    rw [hi,one_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hz 2) (sq_nonneg _)
  have hNonneg : 0 ≤ a*‖x‖ := mul_nonneg ha (norm_nonneg _)
  simpa only [Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg y),abs_of_nonneg hNonneg]
    using Real.sqrt_le_sqrt hSq

end PeriodicAcoustic.Class65.MiddleWindowRow
