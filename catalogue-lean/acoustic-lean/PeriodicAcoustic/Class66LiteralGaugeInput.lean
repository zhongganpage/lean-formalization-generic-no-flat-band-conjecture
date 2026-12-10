import PeriodicAcoustic.Class66MatchedWeakGauge
import PeriodicAcoustic.Class66MatchedWindow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Smoothness and the coefficient identity for the literal positive
matched family. -/

noncomputable section

open UnitAddTorus MeasureTheory
open scoped ContDiff BigOperators

namespace PeriodicAcoustic.Class66

open Class43 Class47

attribute [local instance] circleHaarMeasureSpace

def matchedHalfDensity (α : Cell → ℝ) (γ : ℝ) : Cell → ℝ :=
  fun x => Real.sqrt (1+γ*α x)

theorem matchedHalfDensity_sq (α : Cell → ℝ) (γ : ℝ)
    (hα : ∀ x, 0 < α x) (hγ : 0 ≤ γ) (x : Cell) :
    matchedHalfDensity α γ x ^ 2 = 1+γ*α x :=
  Real.sq_sqrt (matchedScale_pos (hα x) hγ).le

theorem one_le_matchedHalfDensity (α : Cell → ℝ) (γ : ℝ)
    (hα : ∀ x, 0 < α x) (hγ : 0 ≤ γ) (x : Cell) :
    1 ≤ matchedHalfDensity α γ x := by
  unfold matchedHalfDensity
  apply (Real.le_sqrt zero_le_one (matchedScale_pos (hα x) hγ).le).mpr
  rw [one_pow]
  exact le_add_of_nonneg_right (mul_nonneg hγ (hα x).le)

theorem matchedHalfDensity_smooth (α : Cell → ℝ) (γ : ℝ)
    (hα : ∀ x, 0 < α x) (hγ : 0 ≤ γ)
    (hs : SmoothPeriodicScalar (fun x => (α x : ℂ))) :
    SmoothPeriodicScalar (fun x => (matchedHalfDensity α γ x : ℂ)) := by
  have h : ContDiff ℝ ∞ (fun x => α (torusProjection x)) :=
    Complex.reCLM.contDiff.comp hs
  have hq : ContDiff ℝ ∞ (fun x => 1+γ*α (torusProjection x)) :=
    contDiff_const.add (contDiff_const.mul h)
  exact Complex.ofRealCLM.contDiff.comp
    (hq.sqrt fun x => (matchedScale_pos (hα (torusProjection x)) hγ).ne')

theorem matchedAxialCoefficient_smooth (α : Cell → ℝ) (γ : ℝ)
    (hα : ∀ x, 0 < α x) (hγ : 0 ≤ γ)
    (hs : SmoothPeriodicScalar (fun x => (α x : ℂ))) :
    SmoothPeriodicScalar (fun x => (matchedAxialCoefficient (α x) γ : ℂ)) := by
  have h : ContDiff ℝ ∞ (fun x => α (torusProjection x)) :=
    Complex.reCLM.contDiff.comp hs
  have hq : ContDiff ℝ ∞ (fun x => 1+γ*α (torusProjection x)) :=
    contDiff_const.add (contDiff_const.mul h)
  exact Complex.ofRealCLM.contDiff.comp
    (h.div hq fun x => (matchedScale_pos (hα (torusProjection x)) hγ).ne')

theorem zeroSlopeStationary_eq_matchedField_zero (b : Cell → ℝ) (C : Fin 2 → Fin 2 → ℝ) :
    stationaryField b (fun _ => C) 0 = matchedField b C 0 := by
  funext x i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  all_goals simp [stationaryField,horizontalLift,matchedField,Fin.succ_ne_zero]

theorem literal_matchedField_eq_scaled_stationary
    (α : Cell → ℝ) (C : Fin 2 → Fin 2 → ℝ) (γ : ℝ)
    (hα : ∀ x, 0 < α x) (hγ : 0 ≤ γ) (x : Cell) (i j : Fin 3) :
    matchedField α C γ x i j =
      stationaryField (fun y => matchedAxialCoefficient (α y) γ) (fun _ => C) 0 x i j *
        matchedHalfDensity α γ x^2 := by
  rw [zeroSlopeStationary_eq_matchedField_zero,matchedHalfDensity_sq α γ hα hγ]
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · change α x = (α x/(1+γ*α x))*(1+γ*α x)
    rw [div_mul_cancel₀ _ (matchedScale_pos (hα x) hγ).ne']
  · simp [matchedField]
  · simp [matchedField]
  · simp [matchedField,mul_comm]

theorem zeroSlopeStationary_entry_smooth (b : Cell → ℝ) (C : Fin 2 → Fin 2 → ℝ)
    (hb : SmoothPeriodicScalar (fun x => (b x : ℂ))) (i j : Fin 3) :
    SmoothPeriodicScalar (fun x => (stationaryField b (fun _ => C) 0 x i j : ℂ)) := by
  rw [zeroSlopeStationary_eq_matchedField_zero]
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · exact hb
  · change SmoothPeriodicScalar (fun _ => (0 : ℂ))
    exact contDiff_const
  · change SmoothPeriodicScalar (fun _ => (0 : ℂ))
    exact contDiff_const
  · change SmoothPeriodicScalar (fun x => (((1+0*b x)*C i j : ℝ) : ℂ))
    simp only [zero_mul,add_zero,one_mul]
    exact contDiff_const

theorem scalarPhysicalFlux_smooth (B : Field) (f : Cell → ℝ)
    (hB : ∀ i j, SmoothPeriodicScalar (fun x => (B x i j : ℂ)))
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ))) (i : Fin 3) :
    SmoothPeriodicScalar (scalarPhysicalFlux B f i) := by
  change ContDiff ℝ ∞ (fun x => ∑ j, (B (torusProjection x) i j : ℂ) *
    scalarMomentum j (fun y => (f y : ℂ)) (torusProjection x))
  exact ContDiff.sum fun j _ => (hB i j).mul (smooth_scalarMomentum hf j)

/-- The exact gauge correction uses the ordinary smooth flux of the
literal tensor, with the upper transverse block held fixed after
congruence. -/
theorem exists_literal_matchedPencil_congruence
    (α : Cell → ℝ) (C : Fin 2 → Fin 2 → ℝ) (γ : ℝ)
    (hα : ∀ x, 0 < α x) (hγ : 0 ≤ γ) (hC : ∀ i j, C i j = C j i)
    (hs : SmoothPeriodicScalar (fun x => (α x : ℂ))) (β : Fin 2 → ℝ)
    (r τ₀ E : ℝ) (hE : 0 ≤ E) :
    let τ := matchedHeight τ₀ γ E
    let f := matchedHalfDensity α γ
    let b := fun x => matchedAxialCoefficient (α x) γ
    let B := stationaryField b (fun _ => C) 0
    let hb := (matchedAxialCoefficient_smooth α γ hα hγ hs).continuous
    let hB := continuous_boundedField (stationaryField_continuous b (fun _ => C) 0
      ((Complex.reCLM.continuous.comp hb) : Continuous b) (fun _ _ => continuous_const))
    let hA := matchedField_bounded α (Complex.reCLM.continuous.comp hs.continuous) C γ
    let D := axialProfileDerivative b ((Complex.reCLM.continuous.comp hb) : Continuous b)
    let Q := axialProfileQuadratic b ((Complex.reCLM.continuous.comp hb) : Continuous b)
    ∃ (W : CellL2 →L[ℂ] CellL2) (J : formGraph 0 →L[ℂ] formGraph 0), Function.Bijective J ∧
      J.adjoint.comp ((formPencil B hB E (linkedPhase β 0 r) +
        (Complex.I*(τ : ℂ)) • (D + ((2*r : ℝ) : ℂ) • Q) - ((τ₀^2 : ℝ) : ℂ) • Q +
        fixedGraphPotential W).comp J) =
        complexFormPencil (matchedField α C γ) hA E
          (complexLinkedPhase β 0 ((r : ℂ)+Complex.I*(τ : ℂ))) ∧
      ∀ v, ∀ᵐ x ∂(volume : Measure Cell), W v x =
          (-(∑ i, scalarMomentum i (scalarPhysicalFlux B f i) x)/(f x : ℂ))*v x := by
  intro τ f b B hb hB hA D Q
  let hf := matchedHalfDensity_smooth α γ hα hγ hs
  let hbc : Continuous b := Complex.reCLM.continuous.comp hb
  exact exists_original_matchedPencil_congruence (matchedField α C γ) hA α f γ hγ hα
    (matchedHalfDensity_sq α γ hα hγ) (one_le_matchedHalfDensity α γ hα hγ) hf hbc
    (fun _ => C) (fun _ _ => continuous_const) (fun _ => hC) β 0 hB
    (literal_matchedField_eq_scaled_stationary α C γ hα hγ) (scalarPhysicalFlux B f)
    (scalarPhysicalFlux_smooth B f (zeroSlopeStationary_entry_smooth b C
      (matchedAxialCoefficient_smooth α γ hα hγ hs)) hf)
    (fun _ => Filter.EventuallyEq.rfl) r τ₀ E hE

end PeriodicAcoustic.Class66
