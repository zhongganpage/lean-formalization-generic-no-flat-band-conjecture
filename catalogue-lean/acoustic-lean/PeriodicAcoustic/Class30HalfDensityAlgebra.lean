import PeriodicAcoustic.Class30MobiusOpticalFactor

/-! The half-density product rule behind the axial anticommutator. -/

noncomputable section

namespace PeriodicAcoustic.Class30

/-- The mass derivative cancels the coefficient derivative when the
optical Jacobian times the axial coefficient is constant. -/
theorem halfDensity_derivative_cancels
    (a a' ξ ξ' m m' : ℝ)
    (hm : 0 < m) (hMass : m*m = ξ) (hMassDerivative : 2*m*m' = ξ')
    (hConstant : a'*ξ+a*ξ' = 0) :
    2*a*m'+a'*m = 0 := by
  apply mul_right_cancel₀ hm.ne'
  linear_combination a*hMassDerivative+a'*hMass+hConstant

/-- In the transformed first-order anticommutator, all zeroth-order
terms cancel. The remaining derivative has the exact constant optical scale. -/
theorem halfDensity_axialAnticommutator
    (a a' ξ ξ' m m' M : ℝ) (v v' : ℂ)
    (hm : 0 < m) (hMass : m*m = ξ) (hMassDerivative : 2*m*m' = ξ')
    (hConstant : a'*ξ+a*ξ' = 0) (hScale : a*ξ = M) :
    2*(a : ℂ)*((m' : ℂ)*v+(m : ℂ)*(ξ : ℂ)*v')+(a' : ℂ)*(m : ℂ)*v =
      2*(M : ℂ)*(m : ℂ)*v' := by
  have hc : 2*(a : ℂ)*(m' : ℂ)+(a' : ℂ)*(m : ℂ) = 0 := by
    exact_mod_cast halfDensity_derivative_cancels a a' ξ ξ' m m' hm hMass hMassDerivative hConstant
  have hM : (a : ℂ)*(ξ : ℂ) = (M : ℂ) := by exact_mod_cast hScale
  linear_combination v*hc+2*(m : ℂ)*v'*hM

end PeriodicAcoustic.Class30
