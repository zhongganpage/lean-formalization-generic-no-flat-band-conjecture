import PeriodicAcoustic.Class30HarmonicExtrema
import Mathlib.Analysis.SpecificLimits.Normed

/-! The unit-circle Möbius map and the boundary mode's geometric series. -/

noncomputable section

open scoped ComplexConjugate

namespace PeriodicAcoustic.Class30

def harmonicMobius (r : ℝ) (z : ℂ) : ℂ := (z+(r : ℂ))/(1+(r : ℂ)*z)

private theorem norm_harmonicRadial_mul (r : ℝ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(r : ℂ)*z‖ = |r| := by
  rw [norm_mul,Complex.norm_real,hz,mul_one,Real.norm_eq_abs]

theorem harmonicMobius_denominator_ne_zero (r : ℝ) (z : ℂ) (hr : |r| < 1) (hz : ‖z‖ = 1) :
    1+(r : ℂ)*z ≠ 0 := by
  intro h
  have hm : (r : ℂ)*z = -1 := by
    calc
      _ = (1+(r : ℂ)*z)-1 := by ring
      _ = _ := by rw [h,zero_sub]
  have hnorm := norm_harmonicRadial_mul r z hz
  rw [hm,norm_neg,norm_one] at hnorm
  exact (ne_of_lt hr) hnorm.symm

theorem norm_harmonicMobius (r : ℝ) (z : ℂ) (hr : |r| < 1) (hz : ‖z‖ = 1) :
    ‖harmonicMobius r z‖ = 1 := by
  have hc : conj z*z = 1 := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz,one_pow,Complex.ofReal_one]
  have hconj : conj z*(z+(r : ℂ)) = conj (1+(r : ℂ)*z) := by
    rw [mul_add,hc,map_add,map_one,map_mul,Complex.conj_ofReal]
    ring
  have hnorm : ‖z+(r : ℂ)‖ = ‖1+(r : ℂ)*z‖ := by
    simpa only [norm_mul,Complex.norm_conj,hz,one_mul] using congrArg norm hconj
  rw [harmonicMobius,norm_div,hnorm]
  exact div_self (norm_ne_zero_iff.mpr (harmonicMobius_denominator_ne_zero r z hr hz))

theorem harmonicMobius_inverse (r : ℝ) (z : ℂ) (hr : |r| < 1) (hz : ‖z‖ = 1) :
    harmonicMobius (-r) (harmonicMobius r z) = z := by
  have h₁ := harmonicMobius_denominator_ne_zero r z hr hz
  have h₂ : 1+(((-r : ℝ) : ℂ))*(harmonicMobius r z) ≠ 0 :=
    harmonicMobius_denominator_ne_zero (-r) (harmonicMobius r z)
      (by simpa only [abs_neg] using hr) (norm_harmonicMobius r z hr hz)
  apply (div_eq_iff h₂).mpr
  simp only [Complex.ofReal_neg,neg_mul,← sub_eq_add_neg]
  change (z+(r : ℂ))/(1+(r : ℂ)*z)-(r : ℂ) =
    z*(1-(r : ℂ)*((z+(r : ℂ))/(1+(r : ℂ)*z)))
  apply mul_right_cancel₀ h₁
  simp only [sub_mul,mul_assoc,one_mul,div_mul_cancel₀ _ h₁]
  ring

/-- After stripping the half-integer phase, the boundary mode has an
exact geometric expansion with no negative powers. -/
theorem hasSum_harmonicMobius_boundaryAmplitude (r : ℝ) (z : ℂ)
    (hr : |r| < 1) (hz : ‖z‖ = 1) :
    HasSum (fun n : ℕ => (Real.sqrt (1-r^2) : ℂ)*((-(r : ℂ))^n*z^n))
      ((Real.sqrt (1-r^2) : ℂ)/(1+(r : ℂ)*z)) := by
  have hsmall : ‖(-(r : ℂ))*z‖ < 1 := by
    rw [neg_mul,norm_neg,norm_harmonicRadial_mul r z hz]
    exact hr
  have h := (hasSum_geometric_of_norm_lt_one hsmall).mul_left (Real.sqrt (1-r^2) : ℂ)
  have hCoeff (n : ℕ) :
      ((-(r : ℂ))*z)^n = (-(r : ℂ))^n*z^n := mul_pow _ _ _
  have hden : 1-((-(r : ℂ))*z) = 1+(r : ℂ)*z := by ring
  simpa only [hCoeff,hden,div_eq_mul_inv] using h

end PeriodicAcoustic.Class30
