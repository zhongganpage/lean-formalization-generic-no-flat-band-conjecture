import PeriodicAcoustic.Class18QuantitativeMonodromy
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Bounds on the frozen scalar coefficients give uniform fundamental
matrix and finite boundary solution bounds on the unit interval. -/

noncomputable section

open Matrix Set
open scoped Matrix

namespace PeriodicAcoustic.Class18

open Class69

theorem realScalarFundamental_entry_bound
    (a W : ℝ → ℝ) (F : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hInitial : F 0 = 1)
    (hValue : ∀ t j, HasDerivAt (fun s => F s 0 j) (a t*F t 1 j) t)
    (hFlux : ∀ t j, HasDerivAt (fun s => F s 1 j) (W t*F t 0 j) t)
    (B : ℝ) (hB : 0 ≤ B) (hCoeff : ∀ t ∈ Icc (0:ℝ) 1, |a t| ≤ B ∧ |W t| ≤ B)
    (j i : Fin 2) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    |F t i j| ≤ Real.exp B := by
  let S (t : ℝ) := (F t 0 j)^2+(F t 1 j)^2
  let T (t : ℝ) := 2*(a t+W t)*F t 0 j*F t 1 j
  have hSderiv (t : ℝ) : HasDerivAt S (T t) t := by
    have h := ((hValue t j).mul (hValue t j)).add ((hFlux t j).mul (hFlux t j))
    have hEq : a t*F t 1 j*F t 0 j+F t 0 j*(a t*F t 1 j)+
        (W t*F t 0 j*F t 1 j+F t 1 j*(W t*F t 0 j)) = T t := by
      dsimp only [T]
      ring
    rw [← hEq]
    convert h using 1 <;> first | rfl | funext z; simp [S,pow_two]
  have hTle (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : T t ≤ 2*B*S t := by
    let x := F t 0 j
    let y := F t 1 j
    have hxy : 2*(|x| * |y|) ≤ S t := by
      dsimp only [S]
      change 2*(|x| * |y|) ≤ x^2+y^2
      nlinarith only [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y]
    have hAW : |a t+W t| ≤ 2*B :=
      (abs_add_le _ _).trans ((add_le_add (hCoeff t ht).1 (hCoeff t ht).2).trans_eq (by ring))
    calc
      T t ≤ |T t| := le_abs_self _
      _ = |a t+W t| * (2*(|x| * |y|)) := by
        simp only [T,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),x,y]
        ring
      _ ≤ _ := mul_le_mul hAW hxy (by positivity) (by positivity)
  let Fexp (t : ℝ) := Real.exp (-(2*B)*t)
  let P (t : ℝ) := Fexp t*S t
  have hP (t : ℝ) : HasDerivAt P (Fexp t*(T t-2*B*S t)) t := by
    have hx : HasDerivAt (fun t : ℝ => -(2*B)*t) (-(2*B)) t := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id t).const_mul (-(2*B))
    have h := hx.exp.mul (hSderiv t)
    change HasDerivAt P (Fexp t*(-(2*B))*S t+Fexp t*T t) t at h
    convert h using 1
    ring
  have hAnti : AntitoneOn P (Icc (0:ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t _ => (hP t).continuousAt.continuousWithinAt)
      (fun t _ => (hP t).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(hP x).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hTle x (interior_subset hx)))
  have hOne : P 0 = 1 := by
    have hSom : S 0 = 1 := by
      unfold S
      rw [hInitial]
      fin_cases j <;> norm_num [Matrix.one_apply]
    simp [P,Fexp,hSom]
  have hSle : S t ≤ Real.exp (2*B*t) := by
    have h := hAnti (left_mem_Icc.mpr zero_le_one) ht ht.1
    rw [hOne] at h
    change Real.exp (-(2*B)*t)*S t ≤ 1 at h
    have hM := mul_le_mul_of_nonneg_left h (Real.exp_pos (2*B*t)).le
    rwa [← mul_assoc,← Real.exp_add,
      show 2*B*t+(-(2*B))*t = 0 by ring,Real.exp_zero,one_mul,mul_one] at hM
  have hExp : Real.exp (2*B*t) ≤ (Real.exp B)^2 := by
    rw [pow_two,← Real.exp_add]
    exact Real.exp_le_exp.mpr (by
      have h := mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ 2*B by positivity)
      linarith)
  apply (sq_le_sq₀ (abs_nonneg _) (Real.exp_pos _).le).mp
  rw [sq_abs]
  refine le_trans ?_ (hSle.trans hExp)
  fin_cases i
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

theorem realScalarFundamental_frozenBoundary_solution_bound
    (a W : ℝ → ℝ) (F : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hInitial : F 0 = 1)
    (hValue : ∀ t j, HasDerivAt (fun s => F s 0 j) (a t*F t 1 j) t)
    (hFlux : ∀ t j, HasDerivAt (fun s => F s 1 j) (W t*F t 0 j) t)
    (B : ℝ) (hB : 0 ≤ B) (hCoeff : ∀ t ∈ Icc (0:ℝ) 1, |a t| ≤ B ∧ |W t| ≤ B)
    (u r : Fin 2 → ℂ) (hr : frozenBoundaryMatrix (F 1) *ᵥ u = r) (i : Fin 2) :
    ‖u i‖ ≤ ((Real.exp B+Real.exp (-1))/frozenBoundaryGap)*(‖r 0‖+‖r 1‖) := by
  have hM := realScalarFundamental_det_eq_one a W F hInitial hValue hFlux 1
  have hEntry (i j : Fin 2) : |F 1 i j| ≤ Real.exp B :=
    realScalarFundamental_entry_bound a W F hInitial hValue hFlux B hB hCoeff j i 1
      (right_mem_Icc.mpr zero_le_one)
  exact frozenBoundaryMatrix_solution_bound (F 1) hM _ hEntry u r hr i

end PeriodicAcoustic.Class18
