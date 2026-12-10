import PeriodicAcoustic.Class42UniformAxialAlgebra
import PeriodicAcoustic.Class39OpticalAxialDensity
import PeriodicAcoustic.Class39ConstantTransverseSmallError

/-! Uniform bounds for the scalar optical correction when the
half-density varies over a family. -/

noncomputable section

open UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class42

open Class39

private theorem realAxialDerivative_smooth
    {u : Cell → ℝ} (hu : SmoothPeriodicScalar (fun x => (u x : ℂ))) :
    SmoothPeriodicScalar (fun x => (realCoordinateDeriv 0 u x : ℂ)) :=
  coordinateDeriv_ofReal u hu 0 ▸ hu.coordinateDerivative 0

private theorem realAxialDerivative_budget
    {u : Cell → ℝ} {B : ℝ} {N : ℕ} (hu : AxialDerivativesBounded (N+1) B u) :
    AxialDerivativesBounded N B (realCoordinateDeriv 0 u) := by
  intro n hn x
  have h := hu (n+1) (Nat.succ_le_succ hn) x
  rwa [Function.iterate_succ_apply] at h

/-- Uniform axial orders for the principal coefficient and a positive
half-density give a common budget for the actual scalar correction. -/
theorem axialDensityCorrection_axialDerivativesBounded_uniform
    (N : ℕ) {amin M F : ℝ} (hmin : 0 < amin) (a f : Cell → ℝ)
    (ha : SmoothPeriodicScalar (fun x => (a x : ℂ)))
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ)))
    (hFloor : ∀ x, amin ≤ f x)
    (haB : AxialDerivativesBounded (N+1) M a) (hfB : AxialDerivativesBounded (N+2) F f) :
    AxialDerivativesBounded N
      ((2:ℝ)^N * (2*((2:ℝ)^N*M*F)) * axialPositivePowerBudget amin F N (-1))
      (axialDensityCorrection a f) := by
  have ha' := realAxialDerivative_smooth ha
  have hf' := realAxialDerivative_smooth hf
  have hf'' := realAxialDerivative_smooth hf'
  have ha'B : AxialDerivativesBounded N M (realCoordinateDeriv 0 a) :=
    realAxialDerivative_budget haB
  have hf'B : AxialDerivativesBounded (N+1) F (realCoordinateDeriv 0 f) :=
    realAxialDerivative_budget hfB
  have hf''B : AxialDerivativesBounded N F (realCoordinateDeriv 0 (realCoordinateDeriv 0 f)) :=
    realAxialDerivative_budget hf'B
  let u := realCoordinateDeriv 0 a * realCoordinateDeriv 0 f
  let v := a * realCoordinateDeriv 0 (realCoordinateDeriv 0 f)
  have hu : SmoothPeriodicScalar (fun x => (u x : ℂ)) := by
    change ContDiff ℝ ∞ (fun x : Phase => (u (torusProjection x) : ℂ))
    simpa only [u, Pi.mul_apply, Complex.ofReal_mul, Function.comp_apply] using ha'.mul hf'
  have hv : SmoothPeriodicScalar (fun x => (v x : ℂ)) := by
    change ContDiff ℝ ∞ (fun x : Phase => (v (torusProjection x) : ℂ))
    simpa only [v, Pi.mul_apply, Complex.ofReal_mul, Function.comp_apply] using ha.mul hf''
  have hsum : SmoothPeriodicScalar (fun x => (((u+v) x) : ℂ)) := by
    change ContDiff ℝ ∞ (fun x : Phase => (((u+v) (torusProjection x)) : ℂ))
    simpa only [Pi.add_apply, Complex.ofReal_add, Function.comp_apply] using hu.add hv
  have huB : AxialDerivativesBounded N ((2:ℝ)^N*M*F) u :=
    axialDerivativesBounded_mul_uniform N ha' hf' ha'B
      (fun n hn => hf'B n (hn.trans (Nat.le_succ _)))
  have hvB : AxialDerivativesBounded N ((2:ℝ)^N*M*F) v :=
    axialDerivativesBounded_mul_uniform N ha hf'' (fun n hn => haB n (hn.trans (Nat.le_succ _))) hf''B
  have hsumB : AxialDerivativesBounded N (2*((2:ℝ)^N*M*F)) (u+v) := by
    rw [two_mul]
    exact huB.add hvB hu hv
  let invF (x : Cell) := (f x)^(-1:ℝ)
  have hInv : SmoothPeriodicScalar (fun x => (invF x : ℂ)) :=
    smoothPeriodicScalar_rpow_of_pos hf (fun x => hmin.trans_le (hFloor x)) (-1)
  have hInvB : AxialDerivativesBounded N (axialPositivePowerBudget amin F N (-1)) invF :=
    axialDerivativesBounded_rpow_uniform hmin N (-1) f hf hFloor
      (fun n hn => hfB n (hn.trans (by omega)))
  have he : axialDensityCorrection a f = (u+v)*invF := by
    funext x
    simp only [axialDensityCorrection,u,v,invF,Pi.mul_apply,Pi.add_apply,Real.rpow_neg_one,div_eq_mul_inv]
  rw [he]
  exact axialDerivativesBounded_mul_uniform N hsum hInv hsumB hInvB

end PeriodicAcoustic.Class42
