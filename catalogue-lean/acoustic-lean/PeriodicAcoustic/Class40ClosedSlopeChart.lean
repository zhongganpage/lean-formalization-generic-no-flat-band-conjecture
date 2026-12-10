import PeriodicAcoustic.Class39VariableTransverseNoFlat
import PeriodicAcoustic.Class37StrongTransverse

/-! A marked transverse chart and periodic axial shear are combined in
one smooth chart. Its transformed constant slope has the same periods. -/

noncomputable section

open Function MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff Matrix

namespace PeriodicAcoustic.Class40

open Class37 Class39 Class43
attribute [local instance] circleHaarMeasureSpace

/-- Attach a transverse-dependent axial shift to a transverse product chart. -/
def axialShiftedProductDisplacement (η : Fin 2 → TransverseCell → ℝ) (σ : Cell → ℝ) :
    Fin 3 → Cell → ℝ :=
  Fin.cases σ (fun j x => η j (transversePoint x))

/-- The periodic primitive of the transformed exact part. The constant
period vector is still (c). -/
def closedChartExactPart (ζ : Fin 2 → TransverseCell → ℝ) (ψ : Cell → ℝ)
    (c : TransversePhase) (x : Cell) : ℝ :=
  transverseTransportedAxialProfile ζ ψ x + ∑ j, c j*ζ j (transversePoint x)

/-- The combined forward chart is the transverse coordinate change
followed by removal of the transformed exact part. -/
def closedChartForward (η : Fin 2 → TransverseCell → ℝ) (ψ : Cell → ℝ) (c : TransversePhase) :
    Fin 3 → Cell → ℝ :=
  axialShiftedProductDisplacement η (fun x => -ψ x+∑ j, c j*η j (transversePoint x))

def closedChartInverse (ζ : Fin 2 → TransverseCell → ℝ) (ψ : Cell → ℝ) (c : TransversePhase) :
    Fin 3 → Cell → ℝ :=
  axialShiftedProductDisplacement ζ (closedChartExactPart ζ ψ c)

def closedChartTransportedProfile (ζ : Fin 2 → TransverseCell → ℝ) (ψ : Cell → ℝ)
    (c : TransversePhase) (α : Cell → ℝ) : Cell → ℝ :=
  α ∘ displacementMap (closedChartInverse ζ ψ c)

private theorem transverseProductDisplacement_leftInverse_map (η ζ : Fin 2 → TransverseCell → ℝ)
    (hl : LeftInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η)) :
    LeftInverse (displacementMap (transverseProductDisplacement ζ))
      (displacementMap (transverseProductDisplacement η)) := by
  intro x
  obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
  rw [← displacementLift_descends, ← displacementLift_descends,
    transverseProductDisplacement_leftInverse η ζ hl]

private theorem transverseProductDisplacement_values_cancel
    (η ζ : Fin 2 → TransverseCell → ℝ)
    (hl : LeftInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (x : Cell) (j : Fin 2) :
    ζ j (transversePoint (displacementMap (transverseProductDisplacement η) x)) =
      -η j (transversePoint x) := by
  obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
  rw [← displacementLift_descends]
  have hh := congrFun (transverseProductDisplacement_leftInverse η ζ hl y) j.succ
  change y j.succ + η j (transversePoint (torusProjection y)) +
    ζ j (transversePoint (torusProjection (displacementLift (transverseProductDisplacement η) y))) = y j.succ at hh
  linarith

private theorem axialShiftedProductDisplacement_leftInverse
    (η ζ : Fin 2 → TransverseCell → ℝ) (σ τ : Cell → ℝ)
    (hl : LeftInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (hτ : TransverseFunction τ)
    (hcancel : ∀ x, σ x + τ (displacementMap (transverseProductDisplacement η) x) = 0) :
    LeftInverse (displacementLift (axialShiftedProductDisplacement ζ τ))
      (displacementLift (axialShiftedProductDisplacement η σ)) := by
  intro y
  let x := torusProjection y
  have htrans (j : Fin 2) :
      transversePoint (displacementMap (axialShiftedProductDisplacement η σ) x) j =
        transversePoint (displacementMap (transverseProductDisplacement η) x) j := rfl
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change y 0+σ x+τ (torusProjection (displacementLift (axialShiftedProductDisplacement η σ) y)) = y 0
    rw [displacementLift_descends]
    rw [hτ _ (displacementMap (transverseProductDisplacement η) x)
      (fun i hi => by
        obtain ⟨j,rfl⟩ := Fin.eq_succ_of_ne_zero hi
        exact htrans j)]
    rw [add_assoc,hcancel,add_zero]
  · have hd : η j (transversePoint x)+
        ζ j (transversePoint (displacementMap (transverseProductDisplacement η) x)) = 0 := by
      rw [transverseProductDisplacement_values_cancel η ζ hl]
      exact add_neg_cancel _
    have he : transversePoint
        (torusProjection (displacementLift (axialShiftedProductDisplacement η σ) y)) =
        transversePoint (displacementMap (transverseProductDisplacement η) x) := by
      rw [displacementLift_descends]
      exact funext htrans
    change y j.succ+η j (transversePoint x)+
      ζ j (transversePoint (torusProjection (displacementLift (axialShiftedProductDisplacement η σ) y))) = y j.succ
    rw [he,add_assoc,hd,add_zero]

private theorem coordinate_weight_transverse (η : Fin 2 → TransverseCell → ℝ) (c : TransversePhase) :
    TransverseFunction (fun x => ∑ j, c j*η j (transversePoint x)) := by
  intro x y h
  have he : transversePoint x = transversePoint y := funext fun j => h j.succ (Fin.succ_ne_zero j)
  dsimp only
  rw [he]

private theorem coordinate_weight_smooth (η : Fin 2 → TransverseCell → ℝ)
    (hη : ∀ j, ContDiff ℝ ∞ (η j ∘ transverseTorusProjection)) (c : TransversePhase) :
    ContDiff ℝ ∞ ((fun x => ∑ j, c j*η j (transversePoint x)) ∘ torusProjection) := by
  change ContDiff ℝ ∞ (fun x : Phase => ∑ j, c j*η j (transversePoint (torusProjection x)))
  apply ContDiff.sum
  intro j _
  exact contDiff_const.mul (transverseProductDisplacement_smooth η hη j.succ)

theorem closedChartExactPart_transverse (ζ : Fin 2 → TransverseCell → ℝ)
    (ψ : Cell → ℝ) (c : TransversePhase) (hp : TransverseFunction ψ) :
    TransverseFunction (closedChartExactPart ζ ψ c) := by
  intro x y h
  have he : transversePoint x = transversePoint y := funext fun j => h j.succ (Fin.succ_ne_zero j)
  have hP := hp (displacementMap (transverseProductDisplacement ζ) x)
    (displacementMap (transverseProductDisplacement ζ) y) (fun i hi => by
      obtain ⟨j,rfl⟩ := Fin.eq_succ_of_ne_zero hi
      change x j.succ+(ζ j (transversePoint x) : UnitAddCircle) =
        y j.succ+(ζ j (transversePoint y) : UnitAddCircle)
      rw [he,h j.succ (Fin.succ_ne_zero j)])
  unfold closedChartExactPart transverseTransportedAxialProfile
  rw [Function.comp_apply, Function.comp_apply, hP, he]

theorem closedChartExactPart_smooth (ζ : Fin 2 → TransverseCell → ℝ) (ψ : Cell → ℝ)
    (c : TransversePhase) (hζ : ∀ j, ContDiff ℝ ∞ (ζ j ∘ transverseTorusProjection))
    (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection)) :
    ContDiff ℝ ∞ (closedChartExactPart ζ ψ c ∘ torusProjection) := by
  have he : transverseTransportedAxialProfile ζ ψ ∘ torusProjection =
    (ψ ∘ torusProjection) ∘ displacementLift (transverseProductDisplacement ζ) := by
    funext x
    rw [Function.comp_apply,Function.comp_apply,Function.comp_apply,displacementLift_descends]
    rfl
  change ContDiff ℝ ∞ (fun x => (transverseTransportedAxialProfile ζ ψ ∘ torusProjection) x +
    ((fun y => ∑ j, c j*ζ j (transversePoint y)) ∘ torusProjection) x)
  rw [he]
  exact (hψ.comp (transverseProductDisplacement_smooth ζ hζ).lift).add (coordinate_weight_smooth ζ hζ c)

theorem closedChartForward_smooth (η : Fin 2 → TransverseCell → ℝ) {ψ : Cell → ℝ}
    (hη : ∀ j, ContDiff ℝ ∞ (η j ∘ transverseTorusProjection))
    (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection)) (c : TransversePhase) :
    SmoothDisplacement (closedChartForward η ψ c) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact hψ.neg.add (coordinate_weight_smooth η hη c)
  · exact transverseProductDisplacement_smooth η hη j.succ

theorem closedChartInverse_smooth (ζ : Fin 2 → TransverseCell → ℝ) {ψ : Cell → ℝ}
    (hζ : ∀ j, ContDiff ℝ ∞ (ζ j ∘ transverseTorusProjection))
    (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection)) (c : TransversePhase) :
    SmoothDisplacement (closedChartInverse ζ ψ c) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact closedChartExactPart_smooth ζ ψ c hζ hψ
  · exact transverseProductDisplacement_smooth ζ hζ j.succ

theorem closedChart_lifts_inverse (η ζ : Fin 2 → TransverseCell → ℝ) {ψ : Cell → ℝ}
    (c : TransversePhase) (hp : TransverseFunction ψ)
    (hl : LeftInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (hr : RightInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η)) :
    LeftInverse (displacementLift (closedChartInverse ζ ψ c)) (displacementLift (closedChartForward η ψ c)) ∧
      RightInverse (displacementLift (closedChartInverse ζ ψ c)) (displacementLift (closedChartForward η ψ c)) := by
  constructor
  · apply axialShiftedProductDisplacement_leftInverse η ζ _ _ hl (closedChartExactPart_transverse ζ ψ c hp)
    intro x
    have hsum : (∑ j, c j*ζ j (transversePoint (displacementMap (transverseProductDisplacement η) x))) =
        -(∑ j, c j*η j (transversePoint x)) := by
      simp only [transverseProductDisplacement_values_cancel η ζ hl, mul_neg, Finset.sum_neg_distrib]
    unfold closedChartExactPart transverseTransportedAxialProfile
    rw [Function.comp_apply,transverseProductDisplacement_leftInverse_map η ζ hl,hsum]
    ring
  · apply axialShiftedProductDisplacement_leftInverse ζ η _ _ hr
    · intro x y h
      exact congrArg₂ (fun u v : ℝ => -u+v) (hp x y h) (coordinate_weight_transverse η c x y h)
    · intro x
      have hsum : (∑ j, c j*η j (transversePoint (displacementMap (transverseProductDisplacement ζ) x))) =
          -(∑ j, c j*ζ j (transversePoint x)) := by
        simp only [transverseProductDisplacement_values_cancel ζ η hr, mul_neg, Finset.sum_neg_distrib]
      unfold closedChartExactPart transverseTransportedAxialProfile
      rw [Function.comp_apply,hsum]
      ring

/-- The transformed profile remains smooth. -/
theorem closedChartTransportedProfile_smooth (ζ : Fin 2 → TransverseCell → ℝ)
    (hζ : ∀ j, ContDiff ℝ ∞ (ζ j ∘ transverseTorusProjection)) {ψ α : Cell → ℝ}
    (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection)) (c : TransversePhase)
    (hα : SmoothPeriodicScalar (fun x => (α x : ℂ))) :
    SmoothPeriodicScalar (fun x => (closedChartTransportedProfile ζ ψ c α x : ℂ)) := by
  change ContDiff ℝ ∞ (fun x : Phase => (α (displacementMap (closedChartInverse ζ ψ c) (torusProjection x)) : ℂ))
  simp_rw [← displacementLift_descends]
  exact hα.comp ((closedChartInverse_smooth ζ hζ hψ c).lift)

theorem closedChartTransportedProfile_continuous (ζ : Fin 2 → TransverseCell → ℝ)
    (hζ : ∀ j, ContDiff ℝ ∞ (ζ j ∘ transverseTorusProjection)) {ψ α : Cell → ℝ}
    (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection)) (c : TransversePhase)
    (hα : Continuous α) :
    Continuous (closedChartTransportedProfile ζ ψ c α) :=
  hα.comp (closedChartInverse_smooth ζ hζ hψ c).map_continuous

private theorem transverseFunction_coord_translate {X : Type*} {f : Cell → X}
    (hf : TransverseFunction f) (x : Cell) (t : ℝ) :
    f (x+coordinateShift 0 t) = f x := by
  apply hf
  intro i hi
  simp [coordinateShift,Pi.single_eq_of_ne hi]

private theorem axialShiftedProductDisplacement_axial_translate (η : Fin 2 → TransverseCell → ℝ)
    {σ : Cell → ℝ} (hσ : TransverseFunction σ) (x : Cell) (t : ℝ) :
    displacementMap (axialShiftedProductDisplacement η σ) (x+coordinateShift 0 t) =
      displacementMap (axialShiftedProductDisplacement η σ) x+coordinateShift 0 t := by
  have he (i : Fin 3) : axialShiftedProductDisplacement η σ i (x+coordinateShift 0 t) =
      axialShiftedProductDisplacement η σ i x := by
    refine Fin.cases (transverseFunction_coord_translate hσ x t) (fun j => ?_) i
    exact transverseFunction_coord_translate
      (fun x y h => congrArg (η j) (funext fun l => h l.succ (Fin.succ_ne_zero l))) x t
  simp only [displacementMap,he]
  abel

/-- Axial differentiation commutes with the entire marked chart,
including its periodic shear. -/
theorem realCoordinateDeriv_zero_closedChartTransportedProfile
    (ζ : Fin 2 → TransverseCell → ℝ) {ψ : Cell → ℝ} (hp : TransverseFunction ψ)
    (c : TransversePhase) (α : Cell → ℝ) :
    realCoordinateDeriv 0 (closedChartTransportedProfile ζ ψ c α) =
      closedChartTransportedProfile ζ ψ c (realCoordinateDeriv 0 α) := by
  funext x
  simp only [realCoordinateDeriv,closedChartTransportedProfile,Function.comp_apply,closedChartInverse,
    axialShiftedProductDisplacement_axial_translate ζ (closedChartExactPart_transverse ζ ψ c hp)]

theorem axialDerivativesBounded_closedChartTransportedProfile
    {N : ℕ} {B : ℝ} {α ψ : Cell → ℝ} (h : AxialDerivativesBounded N B α)
    (ζ : Fin 2 → TransverseCell → ℝ) (hp : TransverseFunction ψ) (c : TransversePhase) :
    AxialDerivativesBounded N B (closedChartTransportedProfile ζ ψ c α) := by
  have he (n : ℕ) : (realCoordinateDeriv 0)^[n] (closedChartTransportedProfile ζ ψ c α) =
      closedChartTransportedProfile ζ ψ c ((realCoordinateDeriv 0)^[n] α) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,
        realCoordinateDeriv_zero_closedChartTransportedProfile ζ hp]
  intro n hn x
  rw [he]
  exact h n hn _

end PeriodicAcoustic.Class40

