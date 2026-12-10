import PeriodicAcoustic.Class69LiteralMassTransport

/-! On physical slices the inverse pushed coefficient is precisely the
original transverse metric pulled back by the inverse slice chart,
multiplied by the positive source density. -/

noncomputable section

open scoped Matrix ContDiff BigOperators

namespace PeriodicAcoustic.Class69

theorem massTransportedField_matrix_inv
    (δ ε : Fin 3 → Cell → ℝ) (hδ : SmoothDisplacement δ) (hε : SmoothDisplacement ε)
    (hr : Function.RightInverse (displacementLift ε) (displacementLift δ))
    (B : Field) (ρ : Cell → ℝ) (y : Cell)
    (hB : IsUnit (Matrix.of (B (displacementMap ε y))).det)
    (hρ : ρ (displacementMap ε y) ≠ 0) :
    (Matrix.of (massTransportedField δ ε B ρ y))⁻¹ =
      let x := displacementMap ε y
      let N := Matrix.of (displacementMatrix ε y)
      ρ x • (Nᵀ * (Matrix.of (B x))⁻¹ * N) := by
  let x := displacementMap ε y
  let N := Matrix.of (displacementMatrix ε y)
  let M := Matrix.of (displacementMatrix δ x)
  let S := Matrix.of (B x)
  have hMN : M*N = 1 := displacementMatrix_leftInverse hε hδ hr y
  have hNM : N*M = 1 := mul_eq_one_comm.mp hMN
  have hT : Mᵀ*Nᵀ = 1 := by
    rw [← Matrix.transpose_mul,hNM,Matrix.transpose_one]
  change ((ρ x)⁻¹ • (M*S*Mᵀ))⁻¹ = ρ x • (Nᵀ*S⁻¹*N)
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,inv_mul_cancel₀ hρ,one_smul]
  calc
    _ = M*S*(Mᵀ*Nᵀ)*S⁻¹*N := by simp only [mul_assoc]
    _ = M*(S*S⁻¹)*N := by rw [hT,mul_one,mul_assoc M S S⁻¹]
    _ = _ := by rw [Matrix.mul_nonsing_inv S hB,mul_one,hMN]

namespace TriangularMassChart

variable {ρ : ℝ → ℝ → ℝ → ℝ} (C : TriangularMassChart ρ) {g : Cell → ℝ}
  (D : MassChartDisplacements g C.coordinateMap)

theorem inverse_lift_eq : displacementLift D.inverse = (C.coordinateEquiv.symm : Phase → Phase) := by
  funext x
  obtain ⟨y,rfl⟩ := C.coordinateEquiv.surjective x
  rw [C.coordinateEquiv.symm_apply_apply]
  have h := D.left y
  rw [D.forward_eq] at h
  exact h

theorem inverse_lift_axial (x : Phase) :
    displacementLift D.inverse x 0 = C.axial.map.symm (x 0) := by
  rw [C.inverse_lift_eq D]
  rfl

theorem inverse_displacementMatrix_zero_succ (y : Cell) (i : Fin 2) :
    displacementMatrix D.inverse y 0 i.succ = 0 := by
  obtain ⟨x,rfl⟩ := torusProjection_quotient.surjective y
  let L := fderiv ℝ (displacementLift D.inverse) x
  have hL : HasFDerivAt (displacementLift D.inverse) L x :=
    (D.smooth_inverse.lift.differentiable (by simp) x).hasFDerivAt
  have hVal := (hasFDerivAt_apply 0 (displacementLift D.inverse x)).comp x hL
  have hda : HasDerivAt (C.axial.map.symm : ℝ → ℝ)
      (deriv (C.axial.map.symm : ℝ → ℝ) (x 0)) (x 0) :=
    ((C.axial.inverse_smooth.differentiable (by simp)) (x 0)).hasDerivAt
  have hproj : HasFDerivAt (fun p : Phase => p 0)
      (ContinuousLinearMap.proj 0 : Phase →L[ℝ] ℝ) x := hasFDerivAt_apply 0 x
  have hAx := hda.comp_hasFDerivAt x hproj
  have he : (fun z : Phase => displacementLift D.inverse z 0) =
      (fun z : Phase => C.axial.map.symm (z 0)) := funext (C.inverse_lift_axial D)
  change HasFDerivAt (fun z : Phase => displacementLift D.inverse z 0) _ x at hVal
  rw [he] at hVal
  have hh := congrArg (fun f : Phase →L[ℝ] ℝ => f (Pi.single i.succ 1)) (hVal.unique hAx)
  rw [← D.smooth_inverse.deriv_toMatrix x, LinearMap.toMatrix'_apply]
  change L (Pi.single i.succ 1) 0 = 0
  change L (Pi.single i.succ 1) 0 = deriv (C.axial.map.symm : ℝ → ℝ) (x 0) *
    ((Pi.single i.succ (1:ℝ) : Phase) 0) at hh
  rw [Pi.single_eq_of_ne (Fin.succ_ne_zero i).symm,mul_zero] at hh
  exact hh

/-- The two-dimensional metric on each physical axial slice has
the exact pullback and scalar factor carried by the triangular chart. -/
theorem transported_inverse_transverse_metric (B : Field) (y : Cell)
    (hB : IsUnit (Matrix.of (B (displacementMap D.inverse y))).det)
    (hg : g (displacementMap D.inverse y) ≠ 0) :
    let x := displacementMap D.inverse y
    let N := Matrix.of (displacementMatrix D.inverse y)
    let P := N.submatrix Fin.succ Fin.succ
    ((Matrix.of (massTransportedField D.forward D.inverse B g y))⁻¹).submatrix Fin.succ Fin.succ =
      g x • (Pᵀ * ((Matrix.of (B x))⁻¹).submatrix Fin.succ Fin.succ * P) := by
  dsimp only
  rw [massTransportedField_matrix_inv D.forward D.inverse D.smooth_forward D.smooth_inverse D.right B g y hB hg]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, Fin.sum_univ_succ, C.inverse_displacementMatrix_zero_succ D,
    zero_mul,mul_zero,zero_add]

end TriangularMassChart

end PeriodicAcoustic.Class69

