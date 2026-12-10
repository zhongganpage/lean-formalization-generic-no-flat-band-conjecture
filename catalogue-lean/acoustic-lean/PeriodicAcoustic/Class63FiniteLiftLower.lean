import PeriodicAcoustic.Class63LiftReplaySoundness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A positive subspace of half the lift dimension gives a quantitative
lower bound for its off-diagonal block. -/

noncomputable section

open scoped InnerProductSpace

namespace PeriodicAcoustic.Class63

section

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ X]
  [FiniteDimensional ℂ Y]

/-- The first coordinate identifies a positive subspace of the lift
with the first copy. This avoids choosing any order on the eigenvectors. -/
theorem first_projection_surjective_of_positiveLiftSubspace
    (M : X →L[ℂ] Y) (P : Submodule ℂ (X × Y)) (δ : ℝ) (hδ : 0 < δ)
    (hDim : Module.finrank ℂ P = Module.finrank ℂ X)
    (hPositive : ∀ u : P, δ*(‖u.val.1‖^2+‖u.val.2‖^2) ≤
      2*(inner ℂ u.val.2 (M u.val.1)).re) :
    Function.Surjective (fun u : P => u.val.1) := by
  let F : P →ₗ[ℂ] X := (LinearMap.fst ℂ X Y).comp P.subtype
  have hF : Function.Injective F := by
    intro u v huv
    apply sub_eq_zero.mp
    apply Subtype.ext
    have hZero : ((u-v : P) : X × Y).1 = 0 := by
      change u.val.1-v.val.1 = 0
      exact sub_eq_zero.mpr huv
    have h := hPositive (u-v)
    rw [hZero,map_zero,inner_zero_right,Complex.zero_re,mul_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),
      zero_add] at h
    have hSq : ‖((u-v : P) : X × Y).2‖^2 ≤ 0 :=
      nonpos_of_mul_nonpos_right h hδ
    have hs : ((u-v : P) : X × Y).2 = 0 := norm_eq_zero.mp
      (by nlinarith only [hSq,norm_nonneg (((u-v : P) : X × Y).2)])
    exact Prod.ext hZero hs
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDim).mp hF

/-- A common positive lift gap is a lower singular-value bound for
the finite off-diagonal block. -/
theorem norm_lower_of_positiveLiftSubspace
    (M : X →L[ℂ] Y) (P : Submodule ℂ (X × Y)) (δ : ℝ) (hδ : 0 < δ)
    (hDim : Module.finrank ℂ P = Module.finrank ℂ X)
    (hPositive : ∀ u : P, δ*(‖u.val.1‖^2+‖u.val.2‖^2) ≤
      2*(inner ℂ u.val.2 (M u.val.1)).re) (x : X) :
    δ*‖x‖ ≤ ‖M x‖ := by
  have hSurj := first_projection_surjective_of_positiveLiftSubspace M P δ hδ hDim hPositive
  obtain ⟨u,hu⟩ := hSurj x
  change u.val.1 = x at hu
  let y := u.val.2
  have h := hPositive u
  rw [hu] at h
  change δ*(‖x‖^2+‖y‖^2) ≤ 2*(inner ℂ y (M x)).re at h
  have hInner : (inner ℂ y (M x)).re ≤ ‖y‖*‖M x‖ :=
    (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
  by_contra! hFail
  have hy : 0 < ‖y‖ := by
    by_contra! hny
    have hy0 : y = 0 := norm_eq_zero.mp (le_antisymm hny (norm_nonneg y))
    simp only [hy0,inner_zero_left,Complex.zero_re,mul_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),
      add_zero] at h
    have hx : ‖x‖ ≤ 0 := by nlinarith only [nonpos_of_mul_nonpos_right h hδ,norm_nonneg x]
    exact (not_lt_of_ge (norm_nonneg (M x)))
      (hFail.trans_le (mul_nonpos_of_nonneg_of_nonpos hδ.le hx))
  have hi : δ*(‖x‖^2+‖y‖^2) ≤ 2*‖y‖*‖M x‖ := by
    calc
      _ ≤ 2*(inner ℂ y (M x)).re := h
      _ ≤ 2*(‖y‖*‖M x‖) := mul_le_mul_of_nonneg_left hInner (by norm_num)
      _ = _ := by ring
  have hs : 2*‖y‖*‖M x‖ < 2*‖y‖*(δ*‖x‖) :=
    mul_lt_mul_of_pos_left hFail (by positivity)
  have hEnd : 2*‖y‖*(δ*‖x‖) ≤ δ*(‖x‖^2+‖y‖^2) := by
    have hXY : 2*‖y‖*‖x‖ ≤ ‖x‖^2+‖y‖^2 := by nlinarith only [sq_nonneg (‖x‖-‖y‖)]
    calc
      _ = δ*(2*‖y‖*‖x‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hXY hδ.le
  exact (not_lt_of_ge (hEnd.trans hi)) hs

end

end PeriodicAcoustic.Class63
