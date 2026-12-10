import PeriodicAcoustic.Class20RiccatiInverse

/-! Linearity in the forcing and preservation of the period for the
actual linearized Riccati inverse. -/

noncomputable section

open Set MeasureTheory
open scoped Interval

namespace PeriodicAcoustic.Class20

private theorem periodicFirstOrderInverse_zero_linear
    {a f g : ℝ → ℂ} (ha : Continuous a) (hf : Continuous f) (hg : Continuous g)
    (α β : ℂ) :
    periodicFirstOrderInverse a (fun s => α*f s+β*g s) 0 =
      α*periodicFirstOrderInverse a f 0+β*periodicFirstOrderInverse a g 0 := by
  let W (s : ℝ) := Complex.exp (-(∫ u in 0..s, a u))
  let Z := 1 - Complex.exp (-(∫ u in 0..1, a u))
  have hW : Continuous W :=
    Complex.continuous_exp.comp (intervalIntegral.continuous_primitive
      (fun a b => ha.intervalIntegrable a b) 0).neg
  simp only [periodicFirstOrderInverse_zero]
  change -(∫ s in 0..1, W s*(α*f s+β*g s))/Z =
    α * (-(∫ s in 0..1, W s*f s)/Z) + β * (-(∫ s in 0..1, W s*g s)/Z)
  have hMove (c : ℂ) (u : ℝ → ℂ) :
      (∫ s in 0..1, W s * (c*u s)) = c*(∫ s in 0..1, W s*u s) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (fun _ _ => by ring)
  simp only [mul_add]
  have hF : IntervalIntegrable (fun s => W s * (α*f s)) volume 0 1 :=
    (hW.mul (continuous_const.mul hf)).intervalIntegrable 0 1
  have hG : IntervalIntegrable (fun s => W s * (β*g s)) volume 0 1 :=
    (hW.mul (continuous_const.mul hg)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add hF hG, hMove, hMove]
  ring

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

theorem complexPeriodicFirstOrderInverse_linear {U : Set H} {x d : H} (hx : x ∈ U)
    (hShift : ∀ x ∈ U, ∀ s : ℝ, x + (s : ℂ) • d ∈ U)
    {a f g : H → ℂ} (ha : ContinuousOn a U) (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (α β : ℂ) :
    complexPeriodicFirstOrderInverse d a (fun y => α*f y+β*g y) x =
    α*complexPeriodicFirstOrderInverse d a f x + β*complexPeriodicFirstOrderInverse d a g x := by
  let L (s : ℝ) := x + (s : ℂ) • d
  have hL : Continuous L :=
    continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
  have hMaps : ∀ s : ℝ, L s ∈ U := hShift x hx
  simp only [complexPeriodicFirstOrderInverse_eq_horizontal]
  change periodicFirstOrderInverse (a ∘ L) (fun s => α*f (L s)+β*g (L s)) 0 =
    α*periodicFirstOrderInverse (a ∘ L) (f ∘ L) 0 +
      β*periodicFirstOrderInverse (a ∘ L) (g ∘ L) 0
  exact periodicFirstOrderInverse_zero_linear (ha.comp_continuous hL hMaps)
    (hf.comp_continuous hL hMaps) (hg.comp_continuous hL hMaps) α β

theorem complexPeriodicFirstOrderInverse_add_period {U : Set H} {x d : H} (hx : x ∈ U)
    (hShift : ∀ x ∈ U, ∀ s : ℝ, x + (s : ℂ) • d ∈ U)
    {a f : H → ℂ} (ha : ∀ y ∈ U, a (y+d) = a y) (hf : ∀ y ∈ U, f (y+d) = f y) :
    complexPeriodicFirstOrderInverse d a f (x+d) = complexPeriodicFirstOrderInverse d a f x := by
  simp only [complexPeriodicFirstOrderInverse_eq_horizontal]
  change periodicFirstOrderInverse (fun s : ℝ => a (x+d+(s : ℂ) • d))
      (fun s : ℝ => f (x+d+(s : ℂ) • d)) 0 =
    periodicFirstOrderInverse (fun s : ℝ => a (x+(s : ℂ) • d))
      (fun s : ℝ => f (x+(s : ℂ) • d)) 0
  have hAdd (s : ℝ) : x+d+(s : ℂ) • d = (x+(s : ℂ) • d)+d := by abel
  simp only [hAdd, ha _ (hShift x hx _), hf _ (hShift x hx _)]

theorem linearizedRiccatiInverse_linear {U : Set H} {x d : H} (hx : x ∈ U)
    (hShift : ∀ x ∈ U, ∀ s : ℝ, x + (s : ℂ) • d ∈ U)
    {v f g : H → ℂ} (hv : ContinuousOn v U) (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (h : ℝ) (α β : ℂ) :
    linearizedRiccatiInverse h d v (fun y => α*f y+β*g y) x =
      α*linearizedRiccatiInverse h d v f x + β*linearizedRiccatiInverse h d v g x := by
  let a (y : H) := ((2/h : ℝ) : ℂ) * v y
  let F (y : H) := ((1/h : ℝ) : ℂ) * f y
  let G (y : H) := ((1/h : ℝ) : ℂ) * g y
  change complexPeriodicFirstOrderInverse d a
      (fun y => ((1/h : ℝ) : ℂ) * (α*f y+β*g y)) x =
    α*complexPeriodicFirstOrderInverse d a F x + β*complexPeriodicFirstOrderInverse d a G x
  have hE : (fun y => ((1/h : ℝ) : ℂ) * (α*f y+β*g y)) = (fun y => α*F y+β*G y) := by
    funext y
    dsimp only [F,G]
    ring
  rw [hE]
  exact complexPeriodicFirstOrderInverse_linear hx hShift (continuousOn_const.mul hv)
    (continuousOn_const.mul hf) (continuousOn_const.mul hg) α β

theorem linearizedRiccatiInverse_add_period {U : Set H} {x d : H} (hx : x ∈ U)
    (hShift : ∀ x ∈ U, ∀ s : ℝ, x + (s : ℂ) • d ∈ U)
    {v f : H → ℂ} (hv : ∀ y ∈ U, v (y+d) = v y) (hf : ∀ y ∈ U, f (y+d) = f y) (h : ℝ) :
    linearizedRiccatiInverse h d v f (x+d) = linearizedRiccatiInverse h d v f x := by
  change complexPeriodicFirstOrderInverse d (fun y => ((2/h : ℝ) : ℂ) * v y)
      (fun y => ((1/h : ℝ) : ℂ) * f y) (x+d) =
    complexPeriodicFirstOrderInverse d (fun y => ((2/h : ℝ) : ℂ) * v y)
      (fun y => ((1/h : ℝ) : ℂ) * f y) x
  exact complexPeriodicFirstOrderInverse_add_period hx hShift
    (fun y hy => by rw [hv y hy]) (fun y hy => by rw [hf y hy])

end PeriodicAcoustic.Class20
