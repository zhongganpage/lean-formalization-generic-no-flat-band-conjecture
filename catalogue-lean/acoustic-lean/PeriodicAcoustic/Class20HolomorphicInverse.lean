import PeriodicAcoustic.Class20ParametricIntegral
import PeriodicAcoustic.Class20PeriodicFirstOrder
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The one-period inverse preserves complex differentiability jointly
in the axial coordinate and in any additional momentum parameters. -/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology Interval

namespace PeriodicAcoustic.Class20

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

private def axialShift (direction x : H) (s : ℝ) : H := x + (s : ℂ) • direction

private theorem continuous_axialShift (direction : H) :
    Continuous (fun p : H × ℝ => axialShift direction p.1 p.2) :=
  continuous_fst.add ((Complex.continuous_ofReal.comp continuous_snd).smul continuous_const)

private theorem continuousOn_composedAxialShift
    {Z : Type*} [TopologicalSpace Z] {U : Set H} (direction : H) {a : H → Z}
    (ha : ContinuousOn a U)
    (hShift : ∀ x ∈ U, ∀ s : ℝ, x + (s : ℂ) • direction ∈ U) :
    ContinuousOn (Function.uncurry (fun x s => a (axialShift direction x s)))
      (U ×ˢ (univ : Set ℝ)) :=
  ha.comp (continuous_axialShift direction).continuousOn (fun _ hp => hShift _ hp.1 _)

omit [NormedSpace ℂ H] in
private theorem continuousOn_parametricPrimitive
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {U : Set H} {F : H → ℝ → Z}
    (hF : ContinuousOn (Function.uncurry F) (U ×ˢ (univ : Set ℝ))) :
    ContinuousOn (fun p : H × ℝ => ∫ s in 0..p.2, F p.1 s) (U ×ˢ (univ : Set ℝ)) := by
  have hp : Continuous (fun p : U × ℝ => F (p.1 : H) p.2) := by
    exact hF.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun p => ⟨p.1.property, mem_univ _⟩)
  have hInt : Continuous (fun p : U × ℝ => ∫ s in 0..p.2, F p.1 s) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous
      (μ := volume) (a₀ := 0) (f := fun (x : U) s => F x s) hp
  rw [continuousOn_iff_continuous_domRestrict]
  exact hInt.comp (((continuous_fst.comp continuous_subtype_val).subtype_mk
    fun p => p.property.1).prodMk (continuous_snd.comp continuous_subtype_val))

private def axialPrimitive (direction : H) (a : H → ℂ) (x : H) (s : ℝ) : ℂ :=
  ∫ u in 0..s, a (axialShift direction x u)

/-- A finite-segment formula for the inverse at a complex parameter
point, integrating in the real axial direction. -/
def complexPeriodicFirstOrderInverse (direction : H) (a f : H → ℂ) (x : H) : ℂ :=
  -(∫ s in 0..1, Complex.exp (-axialPrimitive direction a x s) *
       f (axialShift direction x s)) / (1 - Complex.exp (-axialPrimitive direction a x 1))

theorem complexPeriodicFirstOrderInverse_eq_horizontal
    (direction : H) (a f : H → ℂ) (x : H) :
    complexPeriodicFirstOrderInverse direction a f x =
      periodicFirstOrderInverse
        (fun s => a (axialShift direction x s)) (fun s => f (axialShift direction x s)) 0 := by
  rw [periodicFirstOrderInverse_zero]
  rfl

theorem differentiableOn_complexPeriodicFirstOrderInverse [ProperSpace H]
    {U : Set H} (hU : IsOpen U) (direction : H)
    (hShift : ∀ x ∈ U, ∀ s : ℝ, x + (s : ℂ) • direction ∈ U)
    {a f : H → ℂ} {Da Df : H → H →L[ℂ] ℂ}
    (ha : ContinuousOn a U) (hf : ContinuousOn f U)
    (haD : ContinuousOn Da U) (hfD : ContinuousOn Df U)
    (haDiff : ∀ x ∈ U, HasFDerivAt a (Da x) x) (hfDiff : ∀ x ∈ U, HasFDerivAt f (Df x) x)
    (hDen : ∀ x ∈ U, 1 - Complex.exp (-(∫ u in 0..1, a (x + (u : ℂ) • direction))) ≠ 0) :
    DifferentiableOn ℂ (complexPeriodicFirstOrderInverse direction a f) U := by
  let shift := axialShift direction
  let V := U ×ˢ (univ : Set ℝ)
  have hDiff {g : H → ℂ} {Dg : H → H →L[ℂ] ℂ}
      (hg : ∀ x ∈ U, HasFDerivAt g (Dg x) x) {x : H} (hx : x ∈ U) (s : ℝ) :
      HasFDerivAt (fun y => g (shift y s)) (Dg (shift x s)) x := by
    simpa only [ContinuousLinearMap.comp_id, Function.comp_def, id_eq, shift, axialShift] using
      (hg _ (hShift x hx s)).comp x ((hasFDerivAt_id x).add_const ((s : ℂ) • direction))
  let P := axialPrimitive direction a
  let P' (x : H) (s : ℝ) : H →L[ℂ] ℂ := ∫ u in 0..s, Da (shift x u)
  have hPfun : ContinuousOn (Function.uncurry P) V :=
    continuousOn_parametricPrimitive (F := fun x s => a (shift x s)) (continuousOn_composedAxialShift direction ha hShift)
  have hP'fun : ContinuousOn (Function.uncurry P') V :=
    continuousOn_parametricPrimitive (F := fun x s => Da (shift x s)) (continuousOn_composedAxialShift direction haD hShift)
  have hP (x : H) (hx : x ∈ U) (s : ℝ) : HasFDerivAt (fun y => P y s) (P' x s) x :=
    hasFDerivAt_parametricIntervalIntegral (F := fun x u => a (shift x u))
      (D := fun x u => Da (shift x u)) hU (continuousOn_composedAxialShift direction ha hShift) (continuousOn_composedAxialShift direction haD hShift)
      (fun _ hy u => hDiff haDiff hy u) hx 0 s
  let F (x : H) (s : ℝ) : ℂ := Complex.exp (-P x s) * f (shift x s)
  let F' (x : H) (s : ℝ) : H →L[ℂ] ℂ :=
    Complex.exp (-P x s) • Df (shift x s) +
      f (shift x s) • (Complex.exp (-P x s) • -(P' x s))
  have hExp : ContinuousOn (fun p : H × ℝ => Complex.exp (-P p.1 p.2)) V :=
    Complex.continuous_exp.comp_continuousOn hPfun.neg
  have hF : ContinuousOn (Function.uncurry F) V := hExp.mul (continuousOn_composedAxialShift direction hf hShift)
  have hF' : ContinuousOn (Function.uncurry F') V :=
    (hExp.smul (continuousOn_composedAxialShift direction hfD hShift)).add
      ((continuousOn_composedAxialShift direction hf hShift).smul (hExp.smul hP'fun.neg))
  have hFDiff (x : H) (hx : x ∈ U) (s : ℝ) :
      HasFDerivAt (fun y => F y s) (F' x s) x := by
    have he := (Complex.hasDerivAt_exp (-P x s)).comp_hasFDerivAt x (hP x hx s).neg
    exact he.mul (hDiff hfDiff hx s)
  intro x hx
  have hN := hasFDerivAt_parametricIntervalIntegral hU hF hF' hFDiff hx 0 1
  have hN' : DifferentiableAt ℂ (fun y => -(∫ s in 0..1, F y s)) x :=
    hN.differentiableAt.neg
  have hD : DifferentiableAt ℂ (fun y => 1 - Complex.exp (-P y 1)) x :=
    (Complex.differentiable_exp.differentiableAt.comp x
      (hP x hx 1).differentiableAt.neg).const_sub 1
  have hDen' : 1 - Complex.exp (-P x 1) ≠ 0 := hDen x hx
  have hEq : complexPeriodicFirstOrderInverse direction a f =
      (fun y => -(∫ s in 0..1, F y s)) * (fun y => 1 - Complex.exp (-P y 1))⁻¹ := by
    funext y
    simp only [complexPeriodicFirstOrderInverse, div_eq_mul_inv, Pi.mul_apply, Pi.inv_apply]
    rfl
  rw [hEq]
  exact (hN'.mul (hD.inv hDen')).differentiableWithinAt

end PeriodicAcoustic.Class20
