import PeriodicAcoustic.Class30MobiusScalar
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The exact optical Jacobian of the unit-circle Möbius recentering. -/

noncomputable section

open scoped ComplexConjugate

namespace PeriodicAcoustic.Class30

def harmonicMobiusJacobian (r : ℝ) (z : ℂ) : ℝ :=
  (1-r^2)/Complex.normSq (1+(r : ℂ)*z)

theorem hasDerivAt_harmonicMobius (r : ℝ) (z : ℂ) (h : 1+(r : ℂ)*z ≠ 0) :
    HasDerivAt (harmonicMobius r) ((1-(r : ℂ)^2)/(1+(r : ℂ)*z)^2) z := by
  have hnum : HasDerivAt (fun w : ℂ => w+(r : ℂ)) 1 z :=
    (hasDerivAt_id z).add_const _
  have hden : HasDerivAt (fun w : ℂ => 1+(r : ℂ)*w) (r : ℂ) z := by
    simpa only [mul_one,id_eq] using ((hasDerivAt_id z).const_mul (r : ℂ)).const_add 1
  have hderiv := hnum.fun_div hden h
  have hentry : (1*(1+(r : ℂ)*z)-(z+(r : ℂ))*(r : ℂ))/(1+(r : ℂ)*z)^2 =
      (1-(r : ℂ)^2)/(1+(r : ℂ)*z)^2 := by
    congr 1
    ring
  change HasDerivAt (fun w : ℂ => (w+(r : ℂ))/(1+(r : ℂ)*w))
    ((1-(r : ℂ)^2)/(1+(r : ℂ)*z)^2) z
  rw [hentry] at hderiv
  exact hderiv

theorem harmonicMobiusJacobian_mul_axial (κ r : ℝ) (z : ℂ) (hr : |r| < 1) (hz : ‖z‖ = 1) :
    harmonicMobiusJacobian r z*(κ*Complex.normSq (1+(r : ℂ)*z)) = κ*(1-r^2) := by
  have hden := harmonicMobius_denominator_ne_zero r z hr hz
  have hn : Complex.normSq (1+(r : ℂ)*z) ≠ 0 := fun h => hden (Complex.normSq_eq_zero.mp h)
  unfold harmonicMobiusJacobian
  field_simp [hn]

end PeriodicAcoustic.Class30
