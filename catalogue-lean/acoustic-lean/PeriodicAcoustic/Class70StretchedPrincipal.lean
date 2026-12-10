import PeriodicAcoustic.Class70LayeredShapeAlgebra

/-! The exact stretched-coordinate principal correction under the
physical periodic shear and scalar normalization. -/

noncomputable section

open UnitAddTorus Matrix

namespace PeriodicAcoustic.Class70

def transverseStretch (d : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal (Fin.cases 1 (fun _ : Fin 2 => d))

theorem layeredShearMatrix_mul_transverseStretch (d : ℝ) (s : Fin 2 → ℝ) :
    layeredShearMatrix (fun j => d*s j) * transverseStretch d =
      transverseStretch d * layeredShearMatrix s := by
  ext i j
  simp only [transverseStretch,Matrix.diagonal_mul,Matrix.mul_diagonal]
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [layeredShearMatrix, mul_comm]

theorem transverseStretch_mul_layeredShearMatrix_transpose (d : ℝ) (s : Fin 2 → ℝ) :
    transverseStretch d * (layeredShearMatrix (fun j => d*s j)).transpose =
      (layeredShearMatrix s).transpose * transverseStretch d := by
  have h := congrArg Matrix.transpose (layeredShearMatrix_mul_transverseStretch d s)
  simpa only [Matrix.transpose_mul,transverseStretch,Matrix.diagonal_transpose] using h

theorem stretchedLayeredMatchedField_eq_matrix
    (α : Cell → ℝ) (a : UnitAddCircle → ℝ)
    (v : UnitAddCircle → Fin 2 → ℝ) (G : UnitAddCircle → Fin 2 → Fin 2 → ℝ)
    (d ν : ℝ) (R : Field) (x : Cell) :
    Matrix.of (stretchedLayeredMatchedField α a v G d ν R x) =
      transverseStretch d * (((α x+ν)/a (x 0)) • layeredBlock (a (x 0)) (v (x 0)) (G (x 0)) +
        (Matrix.of (R x)-ν • Matrix.single 0 0 1)) * transverseStretch d := by
  ext i j
  simp only [stretchedLayeredMatchedField,transverseStretch,Matrix.diagonal_mul,Matrix.mul_diagonal,
    Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.single,Matrix.of_apply]
  by_cases h : i = 0 ∧ j = 0
  · have he : 0 = i ∧ 0 = j := ⟨h.1.symm,h.2.symm⟩
    rw [ite_eq_left h,ite_eq_left he,mul_one]
    ring
  · have he : ¬ (0 = i ∧ 0 = j) := fun h' => h ⟨h'.1.symm,h'.2.symm⟩
    rw [ite_eq_right h,ite_eq_right he,mul_zero]
    ring

/-- The reference shape is exactly independent of the scale. The
correction in stretched coordinates is the shear conjugate of
the perturbation and the axial offset, divided by the common scalar. -/
theorem stretchedLayeredMatchedField_normalized_principal
    (α : Cell → ℝ) (a : UnitAddCircle → ℝ)
    (v : UnitAddCircle → Fin 2 → ℝ) (G : UnitAddCircle → Fin 2 → Fin 2 → ℝ)
    (c : Fin 2 → ℝ) (d ν : ℝ) (R : Field) (x : Cell)
    (ha : a (x 0) ≠ 0) (hα : α x+ν ≠ 0) :
    let s := fun j => c j-v (x 0) j/a (x 0)
    let J := layeredShearMatrix s
    let Jd := layeredShearMatrix (fun j => d*s j)
    let D := transverseStretch d
    let B := layeredBlock 1 c (fun i j => transverseSchurShape (a (x 0)) (v (x 0)) (G (x 0)) i j+c i*c j)
    let U := (α x+ν)⁻¹ • (J * (Matrix.of (R x)-ν • Matrix.single 0 0 1) * J.transpose)
    (α x+ν)⁻¹ • (Jd * Matrix.of (stretchedLayeredMatchedField α a v G d ν R x)
      * Jd.transpose) = D * (B+U) * D := by
  intro s J Jd D B U
  let S := Matrix.of (R x)-ν • Matrix.single (0 : Fin 3) (0 : Fin 3) (1 : ℝ)
  let Q := ((α x+ν)/a (x 0)) • layeredBlock (a (x 0)) (v (x 0)) (G (x 0)) + S
  have hL : Jd*D = D*J := layeredShearMatrix_mul_transverseStretch d s
  have hR : D*Jd.transpose = J.transpose*D :=
    transverseStretch_mul_layeredShearMatrix_transpose d s
  have hBase : (a (x 0))⁻¹ • (J*layeredBlock (a (x 0)) (v (x 0)) (G (x 0))*J.transpose) = B :=
    layeredShear_normalized_congruence (a (x 0)) (v (x 0)) c (G (x 0)) ha
  have hPush : Jd*(D*Q*D)*Jd.transpose = D*(J*Q*J.transpose)*D := by
    calc
      _ = (Jd*D)*Q*(D*Jd.transpose) := by simp only [mul_assoc]
      _ = _ := by rw [hL,hR]; simp only [mul_assoc]
  have hCoef : (α x+ν)⁻¹*((α x+ν)/a (x 0)) = (a (x 0))⁻¹ := by
    rw [div_eq_mul_inv,← mul_assoc,inv_mul_cancel₀ hα,one_mul]
  rw [stretchedLayeredMatchedField_eq_matrix]
  change (α x+ν)⁻¹ • (Jd*(D*Q*D)*Jd.transpose) = D*(B+U)*D
  rw [hPush,← Matrix.smul_mul,← Matrix.mul_smul]
  congr 2
  dsimp only [Q, U]
  rw [mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,smul_add,smul_smul,hCoef,hBase]

end PeriodicAcoustic.Class70
