import PeriodicAcoustic.Class69MassTransportExclusion

/-! The physical pushforward retains symmetry and uniform ellipticity. -/

noncomputable section

open scoped BigOperators Matrix

namespace PeriodicAcoustic.Class69

private theorem matrix_quadratic_apply (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Phase) :
    (∑ i, ∑ j, M i j*(v i*v j)) = v ⬝ᵥ (M *ᵥ v) := by
  simp only [dotProduct,Matrix.mulVec,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem massTransportedField_continuous (δ ε : Fin 3 → Cell → ℝ)
    (hδ : SmoothDisplacement δ) (hε : SmoothDisplacement ε)
    (B : Field) (hB : ∀ i j, Continuous (fun x => B x i j))
    (ρ : Cell → ℝ) (hρ : Continuous ρ) (hpos : ∀ x, 0 < ρ x) (i j : Fin 3) :
    Continuous (fun y => massTransportedField δ ε B ρ y i j) := by
  let X := displacementMap ε
  have hX : Continuous X := hε.map_continuous
  let M (y : Cell) := displacementMatrix δ (X y)
  have hM (i j : Fin 3) : Continuous (fun y => M y i j) :=
    (hδ.matrix_continuous i j).comp hX
  change Continuous (fun y => (ρ (X y))⁻¹ *
    ((Matrix.of (M y) * Matrix.of (B (X y)) * (Matrix.of (M y))ᵀ) i j))
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply]
  exact ((hρ.comp hX).inv₀ (fun y => (hpos (X y)).ne')).mul
    (continuous_finsetSum _ fun l _ =>
      (continuous_finsetSum _ fun m _ => (hM i m).mul ((hB m l).comp hX)).mul (hM j l))

theorem massTransportedField_symmetric (δ ε : Fin 3 → Cell → ℝ)
    (B : Field) (hB : ∀ x i j, B x i j = B x j i) (ρ : Cell → ℝ) :
    ∀ y i j, massTransportedField δ ε B ρ y i j = massTransportedField δ ε B ρ y j i := by
  intro y i j
  let x := displacementMap ε y
  let M := Matrix.of (displacementMatrix δ x)
  let S := Matrix.of (B x)
  have hS : Sᵀ = S := Matrix.ext fun i j => hB x j i
  have hT : ((ρ x)⁻¹ • (M*S*Mᵀ))ᵀ = (ρ x)⁻¹ • (M*S*Mᵀ) := by
    simp only [Matrix.transpose_smul,Matrix.transpose_mul,Matrix.transpose_transpose,hS,mul_assoc]
  exact (congrArg (fun Q : Matrix (Fin 3) (Fin 3) ℝ => Q i j) hT).symm

theorem massTransportedField_elliptic (δ ε : Fin 3 → Cell → ℝ)
    (hδ : SmoothDisplacement δ) (hε : SmoothDisplacement ε)
    (hr : Function.RightInverse (displacementLift ε) (displacementLift δ))
    (B : Field) (hB : ∀ i j, Continuous (fun x => B x i j))
    (a : ℝ) (ha : 0 < a) (hEll : RealElliptic B a)
    (ρ : Cell → ℝ) (hρ : Continuous ρ) (hpos : ∀ x, 0 < ρ x) :
    ∃ b : ℝ, 0 < b ∧ RealElliptic (massTransportedField δ ε B ρ) b := by
  apply exists_realElliptic_of_positive_continuous_field _
    (massTransportedField_continuous δ ε hδ hε B hB ρ hρ hpos)
  intro y v hv
  let x := displacementMap ε y
  let M := Matrix.of (displacementMatrix δ x)
  let N := Matrix.of (displacementMatrix ε y)
  let S := Matrix.of (B x)
  let w := Mᵀ *ᵥ v
  have hMN : M*N = 1 := displacementMatrix_leftInverse hε hδ hr y
  have hw : w ≠ 0 := by
    intro h
    apply hv
    have hback : Nᵀ *ᵥ w = v := by
      rw [show Nᵀ *ᵥ w = (M*N)ᵀ *ᵥ v by
        rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec]]
      rw [hMN,Matrix.transpose_one,Matrix.one_mulVec]
    rw [h,Matrix.mulVec_zero] at hback
    exact hback.symm
  have hsum : 0 < ∑ i, w i^2 := by
    obtain ⟨i,hi⟩ : ∃ i, w i ≠ 0 := by
      by_contra! hzero
      exact hw (funext hzero)
    exact (sq_pos_of_ne_zero hi).trans_le
      (Finset.single_le_sum (fun j _ => sq_nonneg (w j)) (Finset.mem_univ i))
  have hQ : 0 < w ⬝ᵥ (S *ᵥ w) := by
    rw [← matrix_quadratic_apply]
    exact (mul_pos ha hsum).trans_le (hEll x w)
  have hcalc : v ⬝ᵥ (((ρ x)⁻¹ • (M*S*Mᵀ)) *ᵥ v) =
      (ρ x)⁻¹ * (w ⬝ᵥ (S *ᵥ w)) := by
    rw [Matrix.smul_mulVec,dotProduct_smul,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose]
    rfl
  change 0 < ∑ i, ∑ j, ((ρ x)⁻¹ • (M*S*Mᵀ)) i j*(v i*v j)
  rw [matrix_quadratic_apply,hcalc]
  exact mul_pos (inv_pos.mpr (hpos x)) hQ

end PeriodicAcoustic.Class69

