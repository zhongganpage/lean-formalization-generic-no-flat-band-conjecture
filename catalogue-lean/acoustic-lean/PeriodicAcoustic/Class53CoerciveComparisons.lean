import PeriodicAcoustic.Class53RetainedTestConsistency

/-! The full retained forms are monotone under growing finite sets and
inherit the constant coercive kinetic bound at every stage. -/

noncomputable section

open UnitAddTorus Matrix
open scoped BigOperators Matrix

namespace PeriodicAcoustic.Class53

attribute [local instance] circleHaarMeasureSpace

/-- Euclidean quadratic lower bound for the constant material matrix. -/
def ConstantMatrixLower (C : MaterialMatrix) (a : ℝ) : Prop :=
  ∀ v : Fin 3 → ℂ, a*(∑ i, ‖v i‖^2) ≤ (star v ⬝ᵥ (C *ᵥ v)).re

theorem constantMatrixDiagonal_lower (C : MaterialMatrix) (a : ℝ)
    (hC : ConstantMatrixLower C a) (k : Phase) (r : Index) :
    a*modeWeight k r ≤ constantMatrixDiagonal C k r := by
  have h := hC (fun j => (momentum k r j : ℂ))
  change a*(∑ j : Fin 3, ‖(momentum k r j : ℂ)‖^2) ≤ constantMatrixDiagonal C k r at h
  simpa only [modeWeight,Complex.norm_real,Real.norm_eq_abs,sq_abs] using h

theorem constantMatrixEnergy_ge_grad (C : MaterialMatrix) (a : ℝ)
    (hC : ConstantMatrixLower C a) {k : Phase} (u : FormVector k) :
    a*(∑ j, ‖u.grad j‖^2) ≤ constantMatrixEnergy C u := by
  have hG := gradient_parseval k u.val u.grad u.grad_coeff
  have hnorm : (∑ i, ∫ x, ‖u.grad i x‖^2) = ∑ i, ‖u.grad i‖^2 :=
    Finset.sum_congr rfl fun i _ => (mass_fourierCoeff _).symm.trans (mass_eq_norm _)
  rw [hnorm] at hG
  have hl := hG.mul_left a
  have hr := constantMatrixDiagonal_hasSum C u
  rw [← hl.tsum_eq,← hr.tsum_eq]
  exact hl.summable.tsum_le_tsum (fun r => by
    have h := mul_le_mul_of_nonneg_right (constantMatrixDiagonal_lower C a hC k r)
      (sq_nonneg ‖mFourierCoeff u.val r‖)
    simpa only [mul_assoc] using h) hr.summable

/-- Keep the constant kinetic energy on all modes and use only
completely retained stencil outputs. -/
def retainedMatrixEnergy {ι : Type*} [Fintype ι] (D : WeightedMatrixSquares ι)
    (F : Finset Index) {k : Phase} (u : FormVector k) : ℝ :=
  constantMatrixEnergy D.constant u+
    ∑ j, ∑ l ∈ retainedMatrixOutputs (D.factor j) F,
      D.weight j*∑ i, ‖matrixStencilRow (D.factor j) k (mFourierCoeff u.val) l i‖^2

theorem retainedMatrixOutputs_mono (L : MatrixStencil) {F G : Finset Index} (h : F ⊆ G) :
    retainedMatrixOutputs L F ⊆ retainedMatrixOutputs L G := by
  intro l hl
  obtain ⟨hReach,hRet⟩ := (mem_retainedMatrixOutputs_iff L F l).mp hl
  obtain ⟨r,hr,hlr⟩ := Finset.mem_biUnion.mp hReach
  exact (mem_retainedMatrixOutputs_iff L G l).mpr
    ⟨Finset.mem_biUnion.mpr ⟨r,h hr,hlr⟩,fun p hp => h (hRet p hp)⟩

theorem retainedMatrixEnergy_mono {ι : Type*} [Fintype ι] (D : WeightedMatrixSquares ι)
    {F G : Finset Index} (h : F ⊆ G) {k : Phase} (u : FormVector k) :
    retainedMatrixEnergy D F u ≤ retainedMatrixEnergy D G u := by
  unfold retainedMatrixEnergy
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum_of_subset_of_nonneg (retainedMatrixOutputs_mono (D.factor j) h)
  intro l _ _
  exact mul_nonneg (D.weight_nonneg j) (Finset.sum_nonneg fun i _ => sq_nonneg _)

theorem retainedMatrixEnergy_ge_grad {ι : Type*} [Fintype ι] (D : WeightedMatrixSquares ι)
    (a : ℝ) (hC : ConstantMatrixLower D.constant a) (F : Finset Index) {k : Phase}
    (u : FormVector k) :
    a*(∑ j, ‖u.grad j‖^2) ≤ retainedMatrixEnergy D F u := by
  have h := constantMatrixEnergy_ge_grad D.constant a hC u
  have hn : 0 ≤ ∑ j, ∑ l ∈ retainedMatrixOutputs (D.factor j) F,
      D.weight j*∑ i, ‖matrixStencilRow (D.factor j) k (mFourierCoeff u.val) l i‖^2 :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ =>
      mul_nonneg (D.weight_nonneg j) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  unfold retainedMatrixEnergy
  linarith only [h,hn]

theorem retainedMatrixEnergy_le_actual {ι : Type*} [Fintype ι] (D : WeightedMatrixSquares ι)
    (F : Finset Index) {k : Phase} (u : FormVector k) :
    retainedMatrixEnergy D F u ≤ matrixWeakEnergy D.field u := by
  rw [retainedMatrixEnergy,matrixWeakEnergy_eq_rows,(constantMatrixDiagonal_hasSum D.constant u).tsum_eq]
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro j _
  exact ((matrixStencilRow_hasSum (D.factor j) u).summable.mul_left (D.weight j)).sum_le_tsum _
    (fun l _ => mul_nonneg (D.weight_nonneg j) (Finset.sum_nonneg fun i _ => sq_nonneg _))

end PeriodicAcoustic.Class53
