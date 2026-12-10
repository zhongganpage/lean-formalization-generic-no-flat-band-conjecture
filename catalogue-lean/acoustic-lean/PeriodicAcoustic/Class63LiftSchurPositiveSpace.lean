import PeriodicAcoustic.Class63LiftReplaySoundness

/-! A core positive gap and an exterior positive gap give a uniform
positive gap on their triangularly lifted subspace. -/

noncomputable section

open scoped InnerProductSpace

namespace PeriodicAcoustic.Class63

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-- Schur elimination on the quadratic pairing of the two full blocks. -/
theorem liftSchur_transformed_pairing
    (A : X →L[ℂ] X) (C : Y →L[ℂ] X) (D : Y →L[ℂ] Y)
    (Q : X →L[ℂ] Y) (hD : IsSelfAdjoint D) (hQ : D.comp Q = C.adjoint)
    (x : X) (y : Y) :
    let z := y-Q x
    (inner ℂ x (A x+C z)).re+(inner ℂ z (C.adjoint x+D z)).re =
      (inner ℂ x (A x-C (Q x))).re+(inner ℂ y (D y)).re := by
  intro z
  have hDx : D (Q x) = C.adjoint x := congrArg (fun T : X →L[ℂ] Y => T x) hQ
  have hDx' : C.adjoint x+D z = D y := by
    change C.adjoint x+D (y-Q x) = D y
    rw [map_sub,hDx]
    abel
  have hC : inner ℂ x (C y) = inner ℂ (Q x) (D y) := by
    rw [← ContinuousLinearMap.adjoint_inner_left,← hDx]
    exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hD) (Q x) y
  rw [hDx']
  change (inner ℂ x (A x+C (y-Q x))).re+
      (inner ℂ (y-Q x) (D y)).re = _
  simp only [map_sub,inner_add_right,inner_sub_right,inner_sub_left,hC,Complex.add_re,Complex.sub_re]
  ring

omit [CompleteSpace X] [CompleteSpace Y] in
/-- This norm loss depends only on the exterior correction norm, so
the same bound applies to all larger finite Fourier sections. -/
theorem liftSchur_transformed_norm_bound (Q : X →L[ℂ] Y) (x : X) (y : Y) :
    ‖x‖^2+‖y-Q x‖^2 ≤ 2*(1+‖Q‖^2)*(‖x‖^2+‖y‖^2) := by
  have h := (norm_sub_le y (Q x)).trans (add_le_add (le_refl ‖y‖) (Q.le_opNorm x))
  have hsq := pow_le_pow_left₀ (norm_nonneg (y-Q x)) h 2
  have hY : 0 ≤ ‖Q‖^2*‖y‖^2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  nlinarith only [hsq,sq_nonneg (‖y‖-‖Q‖*‖x‖),sq_nonneg ‖x‖,hY]

theorem liftSchur_transformed_positive_gap
    (A : X →L[ℂ] X) (C : Y →L[ℂ] X) (D : Y →L[ℂ] Y)
    (Q : X →L[ℂ] Y) (hD : IsSelfAdjoint D) (hQ : D.comp Q = C.adjoint)
    (δ : ℝ) (hδ : 0 ≤ δ) (x : X) (y : Y)
    (hx : δ*‖x‖^2 ≤ (inner ℂ x (A x-C (Q x))).re)
    (hy : δ*‖y‖^2 ≤ (inner ℂ y (D y)).re) :
    let z := y-Q x
    (δ/(2*(1+‖Q‖^2)))*(‖x‖^2+‖z‖^2) ≤
      (inner ℂ x (A x+C z)).re+(inner ℂ z (C.adjoint x+D z)).re := by
  intro z
  let K := 2*(1+‖Q‖^2)
  have hK : 0 < K := by dsimp only [K]; positivity
  rw [liftSchur_transformed_pairing A C D Q hD hQ x y]
  calc
    _ ≤ (δ/K)*(K*(‖x‖^2+‖y‖^2)) :=
      mul_le_mul_of_nonneg_left (liftSchur_transformed_norm_bound Q x y) (div_nonneg hδ hK.le)
    _ = δ*(‖x‖^2+‖y‖^2) := by field_simp [hK.ne']
    _ ≤ _ := by rw [mul_add]; exact add_le_add hx hy

end PeriodicAcoustic.Class63
