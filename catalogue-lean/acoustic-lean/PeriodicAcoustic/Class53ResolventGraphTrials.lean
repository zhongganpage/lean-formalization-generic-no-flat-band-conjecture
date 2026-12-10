import PeriodicAcoustic.Class53ThresholdTrials
import PeriodicAcoustic.CoerciveInverse

/-! Variational trial spaces on the physical resolvent and on the
positive shifted form graph. -/

noncomputable section

open scoped InnerProductSpace

namespace PeriodicAcoustic.Class53

variable {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace G] [CompleteSpace H]

/-- A strict negative trial for the graph pencil at a positive
physical resolvent threshold. -/
def GraphThresholdNegativeTrial (V : G →L[ℂ] H) (A : G →L[ℂ] G)
    (τ : ℝ) (U : Submodule ℂ G) : Prop :=
  ∀ u ∈ U, u ≠ 0 → τ * (inner ℂ u (A u)).re < ‖V u‖^2

private theorem re_inner_reverse {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (x y : X) : (inner ℂ x y).re = (inner ℂ y x).re := by
  rw [← inner_conj_symm y x,Complex.conj_re]

omit [CompleteSpace G] in
private theorem re_inner_map_sub_smul (A : G →L[ℂ] G)
    (hA : A.toLinearMap.IsSymmetric) (w u : G) (τ : ℝ) :
    (inner ℂ (w-τ • u) (A (w-τ • u))).re =
      (inner ℂ w (A w)).re - 2*τ*(inner ℂ u (A w)).re +
        τ^2*(inner ℂ u (A u)).re := by
  have hCross : (inner ℂ w (A u)).re = (inner ℂ u (A w)).re :=
    (re_inner_reverse w (A u)).trans (congrArg Complex.re (hA u w))
  have hMap : A (τ • u) = τ • A u := (A.restrictScalars ℝ).map_smul τ u
  simp only [map_sub,hMap,inner_sub_left,inner_sub_right,
    inner_smul_left_eq_smul,inner_smul_right_eq_smul,
    Complex.sub_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,hCross]
  ring

/-- Sending a graph trial to its physical value preserves strict
negativity of the resolvent threshold pencil. -/
theorem graphThresholdNegative_to_resolvent
    (V : G →L[ℂ] H) (A K : G →L[ℂ] G) (hInv : A.comp K = 1)
    (hSym : A.toLinearMap.IsSymmetric) {c : ℝ} (hc : 0 ≤ c) (hCoer : ComplexCoercive A c)
    {τ : ℝ} (hτ : 0 < τ) (u : G)
    (hu : τ*(inner ℂ u (A u)).re < ‖V u‖^2) :
    τ*‖V u‖^2 < (inner ℂ (V u) (V (K (V.adjoint (V u))))).re := by
  let x := V u
  let w := K (V.adjoint x)
  have hAw : A w = V.adjoint x :=
    congrArg (fun L : G →L[ℂ] G => L (V.adjoint x)) hInv
  have hCross : (inner ℂ u (A w)).re = ‖x‖^2 := by
    rw [hAw,ContinuousLinearMap.adjoint_inner_right]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
  have hW : (inner ℂ w (A w)).re = (inner ℂ x (V w)).re := by
    rw [hAw,ContinuousLinearMap.adjoint_inner_right,re_inner_reverse (V w) x]
  have hPos := (mul_nonneg hc (sq_nonneg ‖w-τ • u‖)).trans (hCoer (w-τ • u))
  rw [re_inner_map_sub_smul A hSym w u τ,hCross,hW] at hPos
  have hStrict := mul_lt_mul_of_pos_left hu hτ
  change τ*‖x‖^2 < (inner ℂ x (V w)).re
  nlinarith only [hPos,hStrict]

/-- The inverse graph lift of a physical negative trial is a strictly
negative graph trial at the same threshold. -/
theorem resolventThresholdNegative_to_graph
    (V : G →L[ℂ] H) (A K : G →L[ℂ] G) (hInv : A.comp K = 1)
    {τ : ℝ} (hτ : 0 < τ) (x : H)
    (hx : τ*‖x‖^2 < (inner ℂ x (V (K (V.adjoint x)))).re) :
    let u := K (V.adjoint x)
    τ*(inner ℂ u (A u)).re < ‖V u‖^2 := by
  let u := K (V.adjoint x)
  have hAu : A u = V.adjoint x :=
    congrArg (fun L : G →L[ℂ] G => L (V.adjoint x)) hInv
  have hE : (inner ℂ u (A u)).re = (inner ℂ (V u) x).re := by
    rw [hAu,ContinuousLinearMap.adjoint_inner_right]
  have hPos := sq_nonneg ‖V u-τ • x‖
  rw [norm_sub_sq (𝕜 := ℂ),inner_smul_right_eq_smul,Complex.real_smul,
    RCLike.re_eq_complex_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    norm_smul,Real.norm_eq_abs,abs_of_pos hτ,mul_pow,← hE] at hPos
  change τ*(inner ℂ u (A u)).re < ‖V u‖^2
  have hNeg : τ*‖x‖^2 < (inner ℂ u (A u)).re := by
    rw [hE,re_inner_reverse (V u) x]
    exact hx
  nlinarith only [hPos,mul_lt_mul_of_pos_left hNeg hτ]

end PeriodicAcoustic.Class53
