import PeriodicAcoustic.Class63FiniteLiftLower
import PeriodicAcoustic.Class63LiftGainSingularVector

/-! The half-dimensional positive subspace bounds the return gain by
completion of a square, with no choice of singular vectors. -/

noncomputable section

open scoped InnerProductSpace

namespace PeriodicAcoustic.Class63

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [FiniteDimensional ℂ X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

theorem norm_centeredReturnGain_le_two_of_positiveLiftSubspace
    (M : X ≃L[ℂ] X) (L : Y →L[ℂ] X) (R : X →L[ℂ] Y)
    (P : Submodule ℂ (X × X)) (δ : ℝ) (hδ : 0 < δ)
    (hDim : Module.finrank ℂ P = Module.finrank ℂ X)
    (hPositive : ∀ u : P, δ*(‖u.val.1‖^2+‖u.val.2‖^2) ≤
      2*(inner ℂ u.val.2 (M u.val.1)).re -
        (1/2 : ℝ)*(‖R u.val.1‖^2+‖L.adjoint u.val.2‖^2)) :
    ‖centeredReturnGain M L R‖ ≤ 2 := by
  have hPos' (u : P) : δ*(‖u.val.1‖^2+‖u.val.2‖^2) ≤
      2*(inner ℂ u.val.2 (M.toContinuousLinearMap u.val.1)).re :=
    (hPositive u).trans (sub_le_self _ (by positivity))
  have hSurj := first_projection_surjective_of_positiveLiftSubspace
    M.toContinuousLinearMap P δ hδ hDim hPos'
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  obtain ⟨u,hu⟩ := hSurj (M.symm (L v))
  change u.val.1 = M.symm (L v) at hu
  have h := (show 0 ≤ δ*(‖u.val.1‖^2+‖u.val.2‖^2) by positivity).trans (hPositive u)
  rw [hu,M.apply_symm_apply,← ContinuousLinearMap.adjoint_inner_left] at h
  let w := L.adjoint u.val.2
  change 0 ≤ 2*(inner ℂ w v).re -
    (1/2 : ℝ)*(‖centeredReturnGain M L R v‖^2+‖w‖^2) at h
  have hInner : (inner ℂ w v).re ≤ ‖w‖*‖v‖ :=
    (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
  have hSquare : ‖centeredReturnGain M L R v‖^2 ≤ (2*‖v‖)^2 := by
    nlinarith only [h,hInner,sq_nonneg (‖w‖-2*‖v‖)]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hSquare

end PeriodicAcoustic.Class63
