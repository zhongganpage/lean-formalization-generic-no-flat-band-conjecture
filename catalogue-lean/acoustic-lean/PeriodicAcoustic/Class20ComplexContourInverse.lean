import PeriodicAcoustic.Class20HolomorphicInverse

/-! The holomorphic formula is the bounded inverse of the axial
first-order expression on every horizontal line of the domain. -/

noncomputable section

open Set MeasureTheory
open scoped Interval

namespace PeriodicAcoustic.Class20

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

private def realAxialLine (direction x : H) (s : ℝ) : H := x + (s : ℂ) • direction

private theorem continuous_lineComposition {U : Set H} {x d : H}
    (hx : x ∈ U) (hShift : ∀ x ∈ U, ∀ s : ℝ, x + (s : ℂ) • d ∈ U)
    {a : H → ℂ} (ha : ContinuousOn a U) : Continuous (fun s => a (realAxialLine d x s)) :=
  ha.comp_continuous
    (continuous_const.add (Complex.continuous_ofReal.smul continuous_const))
    (fun s => hShift x hx s)

private theorem periodic_lineComposition {U : Set H} {x d : H}
    (hx : x ∈ U) (hShift : ∀ x ∈ U, ∀ s : ℝ, x + (s : ℂ) • d ∈ U)
    {a : H → ℂ} (ha : ∀ x ∈ U, a (x+d) = a x) :
    Function.Periodic (fun s => a (realAxialLine d x s)) 1 := by
  intro s
  change a (x+((s+1 : ℝ) : ℂ) • d) = a (x+(s : ℂ) • d)
  rw [Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul, ← add_assoc]
  exact ha _ (hShift x hx s)

private theorem realAxialLine_add (d x : H) (s t : ℝ) :
    realAxialLine d (realAxialLine d x t) s = realAxialLine d x (s+t) := by
  simp only [realAxialLine, Complex.ofReal_add, add_smul]
  abel

theorem hasDerivAt_horizontal_complexPeriodicFirstOrderInverse
    {U : Set H} {x d : H} (hx : x ∈ U)
    (hShift : ∀ x ∈ U, ∀ s : ℝ, x + (s : ℂ) • d ∈ U)
    {a f : H → ℂ} (ha : ContinuousOn a U) (hf : ContinuousOn f U)
    (haP : ∀ x ∈ U, a (x+d) = a x) (hfP : ∀ x ∈ U, f (x+d) = f x)
    {c : ℝ} (hc : 0 < c) (hRe : ∀ x ∈ U, c ≤ (a x).re) (t : ℝ) :
    HasDerivAt (fun s : ℝ => complexPeriodicFirstOrderInverse d a f (x + (s : ℂ) • d))
      (a (x + (t : ℂ) • d) * complexPeriodicFirstOrderInverse d a f (x + (t : ℂ) • d) +
        f (x + (t : ℂ) • d)) t := by
  let aL := fun s => a (realAxialLine d x s)
  let fL := fun s => f (realAxialLine d x s)
  have haL : Continuous aL := continuous_lineComposition hx hShift ha
  have hfL : Continuous fL := continuous_lineComposition hx hShift hf
  have haPL : Function.Periodic aL 1 := periodic_lineComposition hx hShift haP
  have hfPL : Function.Periodic fL 1 := periodic_lineComposition hx hShift hfP
  have hReL (s : ℝ) : c ≤ (aL s).re := hRe _ (hShift x hx s)
  have hEq (s : ℝ) : complexPeriodicFirstOrderInverse d a f (realAxialLine d x s) =
      periodicFirstOrderInverse aL fL s := by
    rw [complexPeriodicFirstOrderInverse_eq_horizontal]
    change periodicFirstOrderInverse
      (fun r => a (realAxialLine d (realAxialLine d x s) r))
      (fun r => f (realAxialLine d (realAxialLine d x s) r)) 0 = _
    simp only [realAxialLine_add]
    exact periodicFirstOrderInverse_shift (a := aL) (f := fL) haL haPL s
  change HasDerivAt (fun s : ℝ => complexPeriodicFirstOrderInverse d a f (realAxialLine d x s))
    (aL t * complexPeriodicFirstOrderInverse d a f (realAxialLine d x t) + fL t) t
  simp only [hEq]
  exact hasDerivAt_periodicFirstOrderInverse (a := aL) (f := fL)
    haL hfL haPL hfPL c hc hReL t

theorem norm_complexPeriodicFirstOrderInverse_le
    {U : Set H} {x d : H} (hx : x ∈ U)
    (hShift : ∀ x ∈ U, ∀ s : ℝ, x + (s : ℂ) • d ∈ U)
    {a f : H → ℂ} (ha : ContinuousOn a U) {c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M)
    (hRe : ∀ x ∈ U, c ≤ (a x).re) (hF : ∀ x ∈ U, ‖f x‖ ≤ M) :
    ‖complexPeriodicFirstOrderInverse d a f x‖ ≤ M/c := by
  rw [complexPeriodicFirstOrderInverse_eq_horizontal]
  exact norm_periodicFirstOrderInverse_le
    (a := fun s => a (realAxialLine d x s)) (f := fun s => f (realAxialLine d x s))
    (continuous_lineComposition hx hShift ha) c M hc hM
    (fun s => hRe _ (hShift x hx s)) (fun s => hF _ (hShift x hx s)) 0

theorem differentiableOn_complexPeriodicFirstOrderInverse_of_pos_re [ProperSpace H]
    {U : Set H} (hU : IsOpen U) (d : H)
    (hShift : ∀ x ∈ U, ∀ s : ℝ, x + (s : ℂ) • d ∈ U)
    {a f : H → ℂ} {Da Df : H → H →L[ℂ] ℂ}
    (ha : ContinuousOn a U) (hf : ContinuousOn f U)
    (haD : ContinuousOn Da U) (hfD : ContinuousOn Df U)
    (haDiff : ∀ x ∈ U, HasFDerivAt a (Da x) x) (hfDiff : ∀ x ∈ U, HasFDerivAt f (Df x) x)
    {c : ℝ} (hc : 0 < c) (hRe : ∀ x ∈ U, c ≤ (a x).re) :
    DifferentiableOn ℂ (complexPeriodicFirstOrderInverse d a f) U := by
  apply differentiableOn_complexPeriodicFirstOrderInverse hU d hShift ha hf haD hfD haDiff hfDiff
  intro x hx
  exact one_sub_exp_neg_integral_ne_zero (continuous_lineComposition hx hShift ha) hc
    (fun s => hRe _ (hShift x hx s))

end PeriodicAcoustic.Class20
