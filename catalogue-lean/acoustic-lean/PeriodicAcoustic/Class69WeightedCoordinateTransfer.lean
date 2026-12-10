import PeriodicAcoustic.CoordinateScalarConductivity

/-! Exact conductivity transport in the orientation of a prescribed
forward mass chart. -/

noncomputable section

open Set MeasureTheory
open scoped BigOperators Matrix

namespace PeriodicAcoustic

private theorem displacement_map_leftInverse_of_lift {δ ε : Fin 3 → Cell → ℝ}
    (h : Function.LeftInverse (displacementLift ε) (displacementLift δ)) :
    Function.LeftInverse (displacementMap ε) (displacementMap δ) := by
  intro x
  obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
  rw [← displacementLift_descends,← displacementLift_descends,h]

theorem displacementMatrix_leftInverse {δ ε : Fin 3 → Cell → ℝ}
    (hδ : SmoothDisplacement δ) (hε : SmoothDisplacement ε)
    (h : Function.LeftInverse (displacementLift ε) (displacementLift δ)) (x : Cell) :
    Matrix.of (displacementMatrix ε (displacementMap δ x)) *
      (Matrix.of (displacementMatrix δ x)) = 1 := by
  obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
  have hd := (hε.lift.differentiable (by simp) (displacementLift δ y)).hasFDerivAt.comp y
    (hδ.lift.differentiable (by simp) y).hasFDerivAt
  have hfun : displacementLift ε ∘ displacementLift δ = id := funext h
  rw [hfun] at hd
  have he := hd.unique (hasFDerivAt_id y)
  have hLin := congrArg (fun f : Phase →L[ℝ] Phase => f.toLinearMap) he
  rw [← displacementLift_descends]
  change Matrix.of (displacementMatrix ε (torusProjection (displacementLift δ y))) *
    Matrix.of (displacementMatrix δ (torusProjection y)) = 1
  have hGoal : (fderiv ℝ (displacementLift ε) (displacementLift δ y)).toLinearMap.toMatrix' *
    (fderiv ℝ (displacementLift δ) y).toLinearMap.toMatrix' = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    change ((fderiv ℝ (displacementLift ε) (displacementLift δ y)).toLinearMap.comp
      (fderiv ℝ (displacementLift δ) y).toLinearMap).toMatrix' = 1
    change (fderiv ℝ (displacementLift ε) (displacementLift δ y)).toLinearMap.comp
      (fderiv ℝ (displacementLift δ) y).toLinearMap = LinearMap.id at hLin
    rw [hLin,LinearMap.toMatrix'_id]
  exact (hε.deriv_toMatrix _ ▸ hδ.deriv_toMatrix _ ▸ hGoal)

private theorem matrix_congruence_apply (D A : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    (D * A * Dᵀ) i j = ∑ p, ∑ r, D i p*A p r*D j r := by
  rw [mul_assoc]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, mul_assoc]

/-- A prescribed positive forward Jacobian gives the exact mass in the
original variables of the pulled-back periodic weak eigenvalue equation. -/
theorem smooth_displacement_forward_jacobian_present_iff_weighted
    (δ ε : Fin 3 → Cell → ℝ) (hδ : SmoothDisplacement δ) (hε : SmoothDisplacement ε)
    (hl : Function.LeftInverse (displacementLift ε) (displacementLift δ))
    (hr : Function.RightInverse (displacementLift ε) (displacementLift δ))
    (B A : Field) (ρ : Cell → ℝ) (hρ : BoundedPotential ρ)
    (hJac : displacementJacobian δ = ρ)
    (hForward : ∀ x, ρ x • Matrix.of (A (displacementMap δ x)) =
      (Matrix.of (displacementMatrix δ x)) * Matrix.of (B x) *
        (Matrix.of (displacementMatrix δ x))ᵀ)
    (E : ℝ) (k : Phase) :
    Present A k E ↔ PresentWithPotential B (-(E:ℂ) • potentialOperator ρ hρ) k 0 := by
  have hRight := displacement_map_leftInverse_of_lift hr
  have hBackward (y : Cell) (i j : Fin 3) :
      displacementJacobian ε y * B (displacementMap ε y) i j =
        ∑ p, ∑ r, displacementMatrix ε y i p * A y p r * displacementMatrix ε y j r := by
    let x := displacementMap ε y
    have hxy : displacementMap δ x = y := hRight y
    let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (displacementMatrix δ x)
    let N : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (displacementMatrix ε y)
    have hNM : N*M = 1 := by
      simpa only [hxy,M,N] using displacementMatrix_leftInverse hδ hε hl x
    have hMNt : Mᵀ*Nᵀ = 1 := by
      rw [← Matrix.transpose_mul,hNM,Matrix.transpose_one]
    have hJ := inverse_displacement_jacobian hδ hε hl x
    rw [hJac,hxy,mul_comm] at hJ
    have hA : ρ x • Matrix.of (A y) = M*Matrix.of (B x)*Mᵀ := by
      simpa only [hxy,M] using hForward x
    have hB : ρ x • (N*Matrix.of (A y)*Nᵀ) = Matrix.of (B x) := by
      calc
        _ = N*(ρ x • Matrix.of (A y))*Nᵀ := by rw [Matrix.mul_smul,Matrix.smul_mul]
        _ = N*(M*Matrix.of (B x)*Mᵀ)*Nᵀ := by rw [hA]
        _ = (N*M)*Matrix.of (B x)*(Mᵀ*Nᵀ) := by simp only [mul_assoc]
        _ = _ := by rw [hNM,hMNt,one_mul,mul_one]
    have hB' : displacementJacobian ε y • Matrix.of (B x) = N*Matrix.of (A y)*Nᵀ := by
      rw [← hB,smul_smul,hJ,one_smul]
    have hh := congrArg (fun Q : Matrix (Fin 3) (Fin 3) ℝ => Q i j) hB'
    rw [matrix_congruence_apply] at hh
    simpa only [x,N,Matrix.smul_apply,smul_eq_mul,Matrix.of_apply] using hh
  obtain ⟨hδρ,htransport⟩ :=
    smooth_displacement_present_iff_weighted ε δ hε hδ hr hl A B hBackward
  have htransport' := htransport E k
  simpa only [hJac] using htransport'

end PeriodicAcoustic

