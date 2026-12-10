import PeriodicAcoustic.PassiveSliceSobolev

/-! The passive Wirtinger bound passes to the canonical variable Rayleigh
threshold under a positive uniform passive coefficient floor. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus Set
open scoped BigOperators InnerProductSpace
namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem passiveChartSymm_cont (P : Finset (Fin 3)) : Continuous (passiveSliceChart P).symm :=
  (Homeomorph.piEquivPiSubtypeProd (· ∈ P) (fun _ : Fin 3 => UnitAddCircle)).symm.continuous

private theorem passiveTrialGrad_cont (P : Finset (Fin 3)) (s : PassiveSliceTrialData) (i : Fin 3) :
    Continuous fun y => passiveTrialGradient P s y i :=
  (classicalFourierPolynomial_continuous _ _).comp
    ((passiveChartSymm_cont P).comp (continuous_id.prodMk continuous_const))

private theorem passiveRayleighNumerator_cont {P : Finset (Fin 3)} {C : Field}
    (hC : ∀ i j, Continuous fun x => C x i j) (t : ActiveCell P) (s : PassiveSliceTrialData) :
    Continuous fun y => (pairing C ((passiveSliceChart P).symm (y,t))
      (passiveTrialGradient P s y) (passiveTrialGradient P s y)).re := by
  apply Complex.continuous_re.comp
  simp only [pairing,RCLike.inner_apply]
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact (Complex.continuous_ofReal.comp ((hC i j).comp
    ((passiveChartSymm_cont P).comp (continuous_id.prodMk continuous_const)))).mul
      ((passiveTrialGrad_cont P s j).mul (Complex.continuous_conj.comp (passiveTrialGrad_cont P s i)))

/-- A passive quadratic floor `a` yields the quantitative lower bound
`4π² a` for the whole family of local Rayleigh thresholds. -/
theorem passiveRayleighFloor_ge_poincare {P : Finset (Fin 3)} {C : Field}
    (hP : P.Nonempty) (hC : ∀ i j, Continuous fun x => C x i j) {a : ℝ} (ha : 0 ≤ a)
    (hfloor : ∀ x (z : Fin 3 → ℂ), a * ∑ i : PassiveCoordinate P, ‖z i‖^2 ≤ (pairing C x z z).re)
    (t : ActiveCell P) : a*(2*Real.pi)^2 ≤ passiveRayleighFloor P C t := by
  have := passiveRayleighTrial_nonempty hP
  apply le_csInf (range_nonempty _)
  rintro _ ⟨s,hs⟩
  rw [← hs]
  apply (le_div_iff₀ s.2.2).mpr
  let u := passiveTrialSobolev P s.1
  have hp := passiveSobolev_poincare u (passiveTrialSobolev_zero_mean P s)
  have hterm (i : PassiveCoordinate P) : Integrable (fun y => ‖passiveTrialGradient P s.1 y i‖^2) :=
    ((passiveTrialGrad_cont P s.1 i).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have htr (i : PassiveCoordinate P) :
      (∫ y, ‖passiveTrialGradient P s.1 y i‖^2) = ‖u.grad i‖^2 := by
    rw [← passiveL2_integral_norm_sq]
    exact integral_congr_ae ((passiveTrialSobolev_ae_grad P s.1 i).mono
      fun y hy => congrArg (fun z : ℂ => ‖z‖^2) hy.symm)
  have hz := integral_mono ((integrable_finsetSum _ (fun i _ => hterm i)).const_mul a)
    ((passiveRayleighNumerator_cont hC t s.1).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (fun y => hfloor ((passiveSliceChart P).symm (y,t)) (passiveTrialGradient P s.1 y))
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => hterm i)] at hz
  simp only [htr] at hz
  rw [← passiveTrialSobolev_mass P s.1,mul_assoc]
  exact (mul_le_mul_of_nonneg_left hp ha).trans hz

end PeriodicAcoustic
