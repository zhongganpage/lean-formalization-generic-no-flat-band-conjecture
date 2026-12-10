import PeriodicAcoustic.Class66MatchedHeight
import PeriodicAcoustic.Class66AxialFourierBudget
import PeriodicAcoustic.Class39OpticalFamily
import PeriodicAcoustic.Class42UniformAxialAlgebra

/-! Passing to the matched coefficient changes its axial derivative
budget by a quantity linear in the matching parameter. -/

noncomputable section

open Function UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class66

open Class39 Class42

private theorem axialDerivativesBounded_const (N : ℕ) (A : ℝ) :
    AxialDerivativesBounded N |A| (fun _ : Cell => A) := by
  have hZero (n : ℕ) : (realCoordinateDeriv 0)^[n] (0 : Cell → ℝ) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih]
      funext x
      simp [realCoordinateDeriv]
  intro k _ x
  cases k with
  | zero => exact le_rfl
  | succ k =>
    rw [Function.iterate_succ_apply, show realCoordinateDeriv 0 (fun _ : Cell => A) = 0 by
      funext y
      simp [realCoordinateDeriv], hZero, Pi.zero_apply, abs_zero]
    exact abs_nonneg A

theorem exists_matchedAxialCoefficient_derivative_budget (N : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (α αref : Cell → ℝ) (γ d : ℝ),
      0 ≤ γ → γ ≤ 1 → (∀ x, 0 ≤ α x) →
      SmoothPeriodicScalar (fun x => (α x : ℂ)) →
      SmoothPeriodicScalar (fun x => (αref x : ℂ)) →
      AxialDerivativesBounded N A α → AxialDerivativesBounded N d (α-αref) →
      SmoothPeriodicScalar (fun x => ((matchedAxialCoefficient (α x) γ-αref x : ℝ) : ℂ)) ∧
        AxialDerivativesBounded N (d+γ*K) (fun x => matchedAxialCoefficient (α x) γ-αref x) := by
  let C := axialPositivePowerBudget 1 (A+1) N (-1)
  have hC : 0 ≤ C := by
    cases N <;> simp [C, axialPositivePowerBudget]
  let K := (2:ℝ)^N*((2:ℝ)^N*A*A)*C
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro α αref γ d hγ hγ₁ hα₀ hα href hαB hDiff
  let γα : Cell → ℝ := fun x => γ*α x
  let m : Cell → ℝ := fun _ => -1
  let q := γα-m
  let qInv : Cell → ℝ := fun x => (q x)⁻¹
  have hγα : SmoothPeriodicScalar (fun x => (γα x : ℂ)) := by
    simp only [γα,Complex.ofReal_mul]
    exact contDiff_const.mul hα
  have hm : SmoothPeriodicScalar (fun x => (m x : ℂ)) := by
    change ContDiff ℝ ∞ (fun _ : Phase => ((-1 : ℝ) : ℂ))
    exact contDiff_const
  have hq : SmoothPeriodicScalar (fun x => (q x : ℂ)) := by
    simp only [q, Pi.sub_apply, Complex.ofReal_sub]
    exact hγα.sub hm
  have hq₁ (x : Cell) : 1 ≤ q x := by
    change 1 ≤ γ*α x - (-1)
    linarith only [mul_nonneg hγ (hα₀ x)]
  have hqEq (x : Cell) : q x = 1+γ*α x := by dsimp [q,γα,m]; ring
  have hγaB := axialDerivativesBounded_realScale hαB γ
  have hmB : AxialDerivativesBounded N 1 m := by simpa [m] using axialDerivativesBounded_const N (-1)
  have hqB₀ := hγaB.sub hmB hγα hm
  have hqB : AxialDerivativesBounded N (A+1) q := by
    intro k hk x
    refine (hqB₀ k hk x).trans ?_
    rw [abs_of_nonneg hγ]
    exact add_le_add (mul_le_of_le_one_left hA hγ₁) le_rfl
  have hInv : SmoothPeriodicScalar (fun x => (qInv x : ℂ)) := by
    simpa only [qInv, Real.rpow_neg_one] using
      smoothPeriodicScalar_rpow_of_pos hq (fun x => zero_lt_one.trans_le (hq₁ x)) (-1)
  have hInvB : AxialDerivativesBounded N C qInv := by
    simpa only [C, qInv, Real.rpow_neg_one] using
      axialDerivativesBounded_rpow_uniform (a := 1) zero_lt_one N (-1) q hq hq₁ hqB
  let v := (α*α)*qInv
  have hα₂ : SmoothPeriodicScalar (fun x => ((α*α) x : ℂ)) := by
    simp only [Pi.mul_apply, Complex.ofReal_mul]
    exact hα.mul hα
  have hv : SmoothPeriodicScalar (fun x => (v x : ℂ)) := by
    simp only [v, Pi.mul_apply, Complex.ofReal_mul]
    exact (hα.mul hα).mul hInv
  have hvB : AxialDerivativesBounded N K v :=
    axialDerivativesBounded_mul_uniform N hα₂ hInv
      (axialDerivativesBounded_mul_uniform N hα hα hαB hαB) hInvB
  have hγv : SmoothPeriodicScalar (fun x => ((γ*v x : ℝ) : ℂ)) := by
    simp only [Complex.ofReal_mul]
    exact contDiff_const.mul hv
  have hD : SmoothPeriodicScalar (fun x => ((α-αref) x : ℂ)) := by
    simp only [Pi.sub_apply, Complex.ofReal_sub]
    exact hα.sub href
  have hEq : (fun x => matchedAxialCoefficient (α x) γ-αref x) =
      (α-αref)-(fun x => γ*v x) := by
    funext x
    change matchedAxialCoefficient (α x) γ-αref x =
      α x-αref x-γ*((α x*α x)*(q x)⁻¹)
    rw [hqEq, matchedAxialCoefficient]
    have hne : 1+γ*α x ≠ 0 := by
      rw [← hqEq]
      exact (zero_lt_one.trans_le (hq₁ x)).ne'
    have hne' : 1+α x*γ ≠ 0 := by simpa only [mul_comm (α x) γ] using hne
    field_simp [hne,hne']
    ring
  constructor
  · apply (congrArg (fun u : Cell → ℝ => SmoothPeriodicScalar (fun x => (u x : ℂ))) hEq).mpr
    change ContDiff ℝ ∞ (fun y => (((α-αref)-(fun x => γ*v x)) (torusProjection y) : ℂ))
    simpa only [Pi.sub_apply, Complex.ofReal_sub, Function.comp_apply] using hD.sub hγv
  · rw [hEq]
    simpa only [abs_of_nonneg hγ] using hDiff.sub (axialDerivativesBounded_realScale hvB γ) hD hγv

end PeriodicAcoustic.Class66
