import PeriodicAcoustic.Class30MobiusOpticalFactor

/-! Exact angular momentum factor on the unit circle. -/

noncomputable section

open scoped ComplexConjugate

namespace PeriodicAcoustic.Class30

theorem harmonicMobius_angular_factor (r : ℝ) (z : ℂ) (hr : |r| < 1) (hz : ‖z‖ = 1) :
    z*((1-(r : ℂ)^2)/(1+(r : ℂ)*z)^2) =
      harmonicMobius r z*(harmonicMobiusJacobian r z : ℂ) := by
  let d := 1+(r : ℂ)*z
  have hd : d ≠ 0 := harmonicMobius_denominator_ne_zero r z hr hz
  have hnorm : Complex.normSq d ≠ 0 := fun h => hd (Complex.normSq_eq_zero.mp h)
  have hsq : (Complex.normSq d : ℂ) = d*conj d := (Complex.mul_conj d).symm
  have hzprod : z*conj z = (1 : ℂ) := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz,one_pow,Complex.ofReal_one]
  have hnum : z*conj d = z+(r : ℂ) := by
    dsimp only [d]
    rw [map_add,map_one,map_mul,Complex.conj_ofReal,mul_add,mul_one]
    have heq : z*((r : ℂ)*conj z) = (r : ℂ)*(z*conj z) := by ring
    rw [heq,hzprod,mul_one]
  have hdc : conj d ≠ 0 := by
    intro h
    exact hnorm (by exact_mod_cast (show (Complex.normSq d : ℂ) = 0 by rw [hsq,h,mul_zero]))
  change z*((1-(r : ℂ)^2)/d^2) =
    ((z+(r : ℂ))/d)*(((1-r^2)/Complex.normSq d : ℝ) : ℂ)
  rw [Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_pow,hsq,← hnum]
  field_simp [hd,hdc]

end PeriodicAcoustic.Class30
