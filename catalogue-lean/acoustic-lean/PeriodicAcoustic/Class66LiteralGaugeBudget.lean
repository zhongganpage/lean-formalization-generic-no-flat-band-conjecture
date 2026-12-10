import PeriodicAcoustic.Class66LiteralGaugeInput
import PeriodicAcoustic.Class66PerturbationBudget
import PeriodicAcoustic.Class37SmoothAxialCoupling
import PeriodicAcoustic.Class37StrongTransverse

/-! Common multiplier, axial derivative and gauge-potential bounds for
the literal family with constant transverse matrix. -/

noncomputable section

open UnitAddTorus MeasureTheory
open scoped BigOperators

namespace PeriodicAcoustic.Class66

open Class37 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem realCoordinateDeriv_path {f : Cell → ℝ}
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ))) (i : Fin 3) (x : Cell) :
    HasDerivAt (fun t : ℝ => f (x+coordinateShift i t)) (realCoordinateDeriv i f x) 0 := by
  have h := hf.hasDerivAt_translate x i 0
  rw [coordinateShift_zero,add_zero,coordinateDeriv_ofReal f hf i] at h
  simpa only [Function.comp_def,Complex.reCLM_apply,Complex.ofReal_re] using
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h

theorem realCoordinateDeriv_matchedAxialCoefficient (α : Cell → ℝ) (γ : ℝ)
    (hα : ∀ x, 0 < α x) (hγ : 0 ≤ γ)
    (hs : SmoothPeriodicScalar (fun x => (α x : ℂ))) (i : Fin 3) (x : Cell) :
    realCoordinateDeriv i (fun y => matchedAxialCoefficient (α y) γ) x =
      realCoordinateDeriv i α x/(1+γ*α x)^2 := by
  let a := fun t : ℝ => α (x+coordinateShift i t)
  have ha : HasDerivAt a (realCoordinateDeriv i α x) 0 := realCoordinateDeriv_path hs i x
  have hq : HasDerivAt (fun t => 1+γ*a t) (γ*realCoordinateDeriv i α x) 0 := by
    exact (ha.const_mul γ).const_add 1
  have hq0 : 1+γ*a 0 ≠ 0 := by
    dsimp only [a]
    rw [coordinateShift_zero,add_zero]
    exact (matchedScale_pos (hα x) hγ).ne'
  have h := (ha.div hq hq0).deriv
  change realCoordinateDeriv i (fun y => matchedAxialCoefficient (α y) γ) x = _ at h
  rw [h]
  dsimp only [a]
  rw [coordinateShift_zero,add_zero]
  congr 1
  ring

theorem abs_matchedAxialCoefficient_le (α : Cell → ℝ) (γ M : ℝ)
    (hα : ∀ x, 0 < α x) (hγ : 0 ≤ γ) (hM : ∀ x, |α x| ≤ M) (x : Cell) :
    |matchedAxialCoefficient (α x) γ| ≤ M := by
  have hOne : 1 ≤ 1+γ*α x := le_add_of_nonneg_right (mul_nonneg hγ (hα x).le)
  rw [abs_of_pos (matchedAxialCoefficient_pos (hα x) hγ),matchedAxialCoefficient]
  exact (div_le_self (hα x).le hOne).trans ((le_abs_self _).trans (hM x))

theorem abs_realCoordinateDeriv_matchedAxialCoefficient_le
    (α : Cell → ℝ) (γ D : ℝ) (hα : ∀ x, 0 < α x) (hγ : 0 ≤ γ)
    (hs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (hD : ∀ i x, |realCoordinateDeriv i α x| ≤ D) (i : Fin 3) (x : Cell) :
    |realCoordinateDeriv i (fun y => matchedAxialCoefficient (α y) γ) x| ≤ D := by
  have hOne : 1 ≤ 1+γ*α x := le_add_of_nonneg_right (mul_nonneg hγ (hα x).le)
  rw [realCoordinateDeriv_matchedAxialCoefficient α γ hα hγ hs i x,abs_div,
    abs_of_nonneg (sq_nonneg (1+γ*α x))]
  exact (div_le_self (abs_nonneg _) (by nlinarith only [hOne,sq_nonneg (γ*α x)])).trans (hD i x)

def matchedGaugeUniformCap (M D : ℝ) : ℝ := 9*(D*D/2+M*(D/2+D^2/4))

theorem matchedGaugeUniformCap_nonneg {M D : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D) :
    0 ≤ matchedGaugeUniformCap M D := by
  unfold matchedGaugeUniformCap
  positivity

theorem matchedLiteral_profile_opNorm_bounds
    (α : Cell → ℝ) (γ M D : ℝ) (hα : ∀ x, 0 < α x) (hγ : 0 ≤ γ)
    (hs : SmoothPeriodicScalar (fun x => (α x : ℂ))) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hSize : ∀ x, |α x| ≤ M) (hGrad : ∀ i x, |realCoordinateDeriv i α x| ≤ D) :
    let b := fun x => matchedAxialCoefficient (α x) γ
    let hb := matchedAxialCoefficient_smooth α γ hα hγ hs
    let hbc : Continuous b := Complex.reCLM.continuous.comp hb.continuous
    ‖axialProfileMultiplier b hbc‖ ≤ M ∧
      ‖smoothL2Mul (scalarMomentum 0 (fun x => (b x : ℂ))) (smooth_scalarMomentum hb 0)‖ ≤ D := by
  intro b hb hbc
  constructor
  · rw [axialProfileMultiplier_eq_smooth b hbc hb]
    apply smoothL2Mul_opNorm_le_of_pointwise _ _ hM
    intro x
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact abs_matchedAxialCoefficient_le α γ M hα hγ hSize x
  · apply smoothL2Mul_opNorm_le_of_pointwise _ _ hD
    intro x
    rw [scalarMomentum,coordinateDeriv_ofReal b hb,norm_mul,norm_neg,Complex.norm_I,one_mul,
      Complex.norm_real,Real.norm_eq_abs]
    exact abs_realCoordinateDeriv_matchedAxialCoefficient_le α γ D hα hγ hs hGrad 0 x

/-- At zero residual slope the actual gauge potential is small with γ,
uniformly across a smooth family with common entry and derivative caps. -/
theorem norm_literal_matchedGaugePotential_le
    (α : Cell → ℝ) (C : Fin 2 → Fin 2 → ℝ) (γ M D : ℝ) (hα : ∀ x, 0 < α x)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (hM : 0 ≤ M) (hD : 0 ≤ D) (hC : ∀ i j, |C i j| ≤ M)
    (hSize : ∀ x, |α x| ≤ M) (hGrad : ∀ i x, |realCoordinateDeriv i α x| ≤ D)
    (hHess : ∀ i j x, |realCoordinateDeriv i (realCoordinateDeriv j α) x| ≤ D)
    (x : Cell) :
    let b := fun y => matchedAxialCoefficient (α y) γ
    let f := matchedHalfDensity α γ
    let B := stationaryField b (fun _ => C) 0
    ‖-(∑ i, scalarMomentum i (scalarPhysicalFlux B f i) x)/(f x : ℂ)‖ ≤
      γ*matchedGaugeUniformCap M D := by
  intro b f B
  have hb := matchedAxialCoefficient_smooth α γ hα hγ hs
  have hf := matchedHalfDensity_smooth α γ hα hγ hs
  have hEntry : ∀ i j x, |B x i j| ≤ M := by
    intro i j x
    change |stationaryField b (fun _ => C) 0 x i j| ≤ _
    rw [zeroSlopeStationary_eq_matchedField_zero]
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · exact abs_matchedAxialCoefficient_le α γ M hα hγ hSize x
    · simpa [matchedField] using hM
    · simpa [matchedField] using hM
    · simpa [matchedField] using hC i j
  have hDeriv : ∀ i j x, |realCoordinateDeriv i (fun y => B y i j) x| ≤ D := by
    intro i j x
    change |realCoordinateDeriv i (fun y => stationaryField b (fun _ => C) 0 y i j) x| ≤ _
    rw [zeroSlopeStationary_eq_matchedField_zero]
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · exact abs_realCoordinateDeriv_matchedAxialCoefficient_le α γ D hα hγ hs hGrad 0 x
    · simpa [matchedField,realCoordinateDeriv] using hD
    · simpa [matchedField,realCoordinateDeriv] using hD
    · simpa [matchedField,realCoordinateDeriv] using hD
  exact norm_matchedGaugePotential_le B α f γ D M D hγ hγ1 hD hM hD
    (zeroSlopeStationary_entry_smooth b C hb) hs hf (one_le_matchedHalfDensity α γ hα hγ)
    (matchedHalfDensity_sq α γ hα hγ) hGrad hHess hEntry hDeriv x

end PeriodicAcoustic.Class66
