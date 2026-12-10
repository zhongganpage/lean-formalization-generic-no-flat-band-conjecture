import PeriodicAcoustic.Class20JointAxialLeftSymbol
import PeriodicAcoustic.Class20ParametricIntegral

/-! Holomorphic axial averaging and the positive margin for the
coefficient of the left Riccati factor. -/

noncomputable section

open Set MeasureTheory
open scoped Interval

namespace PeriodicAcoustic.Class20

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- The axial average over one unit period on a joint parameter domain. -/
def jointAxialMean (d : H) (r : H → ℂ) (x : H) : ℂ :=
  ∫ t in (0 : ℝ)..1, r (x+(t : ℂ) • d)

private theorem continuousOn_axialTranslate {U : Set H} {d : H}
    (hShift : ∀ x ∈ U, ∀ s : ℝ, x+(s : ℂ) • d ∈ U)
    {F : Type*} [TopologicalSpace F] {r : H → F} (hr : ContinuousOn r U) :
    ContinuousOn (fun p : H × ℝ => r (p.1+(p.2 : ℂ) • d)) (U ×ˢ (univ : Set ℝ)) :=
  hr.comp (continuous_fst.add
    ((Complex.continuous_ofReal.comp continuous_snd).smul continuous_const)).continuousOn
    (fun p hp => hShift p.1 hp.1 p.2)

theorem differentiableOn_jointAxialMean [ProperSpace H] {U : Set H} (hU : IsOpen U)
    {d : H} (hShift : ∀ x ∈ U, ∀ s : ℝ, x+(s : ℂ) • d ∈ U)
    {r : H → ℂ} (hr : DifferentiableOn ℂ r U) :
    DifferentiableOn ℂ (jointAxialMean d r) U := by
  intro x hx
  have hR := continuousOn_axialTranslate hShift hr.continuousOn
  have hD := continuousOn_axialTranslate hShift (continuousOn_fderiv_of_differentiableOn_complex hU hr)
  have hd (y : H) (hy : y ∈ U) (s : ℝ) :
      HasFDerivAt (fun z => r (z+(s : ℂ) • d)) (fderiv ℂ r (y+(s : ℂ) • d)) y := by
    have ho := (hr.differentiableAt (hU.mem_nhds (hShift y hy s))).hasFDerivAt
    have hs := (hasFDerivAt_id (𝕜 := ℂ) y).add_const ((s : ℂ) • d)
    simpa only [Function.comp_def,id_eq,ContinuousLinearMap.comp_id] using ho.comp y hs
  have he := hasFDerivAt_parametricIntervalIntegral
    (F := fun y s => r (y+(s : ℂ) • d))
    (D := fun y s => fderiv ℂ r (y+(s : ℂ) • d)) hU hR hD hd hx 0 1
  exact he.differentiableAt.differentiableWithinAt

theorem jointAxialMean_axialShift {U : Set H} {d : H}
    (hShift : ∀ x ∈ U, ∀ s : ℝ, x+(s : ℂ) • d ∈ U)
    {r : H → ℂ} (hrP : ∀ x ∈ U, r (x+d) = r x)
    {x : H} (hx : x ∈ U) (s : ℝ) :
    jointAxialMean d r (x+(s : ℂ) • d) = jointAxialMean d r x := by
  let g (t : ℝ) := r (x+(t : ℂ) • d)
  have hP : Function.Periodic g 1 := fun t => by
    change r (x+((t+1 : ℝ) : ℂ) • d) = r (x+(t : ℂ) • d)
    rw [Complex.ofReal_add,Complex.ofReal_one,add_smul,one_smul,← add_assoc]
    exact hrP _ (hShift x hx t)
  have he (t : ℝ) : (x+(s : ℂ) • d)+(t : ℂ) • d = x+((t+s : ℝ) : ℂ) • d := by
    simp only [Complex.ofReal_add,add_smul]
    abel
  simp only [jointAxialMean,he]
  change (∫ t in (0 : ℝ)..1, g (t+s)) = ∫ t in (0 : ℝ)..1, g t
  rw [intervalIntegral.integral_comp_add_right]
  simpa only [zero_add,add_comm (1 : ℝ) s] using hP.intervalIntegral_add_eq s 0

/-- Averaging on an axial contour is a contraction in the supremum norm. -/
theorem norm_jointAxialMean_sub_le {U : Set H} {d : H}
    (hShift : ∀ x ∈ U, ∀ s : ℝ, x+(s : ℂ) • d ∈ U)
    {r v : H → ℂ} (hr : ContinuousOn r U) (hv : ContinuousOn v U)
    {x : H} (hx : x ∈ U) {e : ℝ} (he : ∀ y ∈ U, ‖r y-v y‖ ≤ e) :
    ‖jointAxialMean d r x-jointAxialMean d v x‖ ≤ e := by
  have hLine : Continuous (fun t : ℝ => x+(t : ℂ) • d) :=
    continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
  have hrLine : Continuous (fun t : ℝ => r (x+(t : ℂ) • d)) :=
    hr.comp_continuous hLine (fun t => hShift x hx t)
  have hvLine : Continuous (fun t : ℝ => v (x+(t : ℂ) • d)) :=
    hv.comp_continuous hLine (fun t => hShift x hx t)
  unfold jointAxialMean
  rw [← intervalIntegral.integral_sub (hrLine.intervalIntegrable 0 1)
    (hvLine.intervalIntegrable 0 1)]
  have hBound := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := 1) (f := fun t : ℝ => r (x+(t : ℂ) • d)-v (x+(t : ℂ) • d))
    (fun t _ => he _ (hShift x hx t))
  simpa only [sub_zero,abs_one,mul_one] using hBound

/-- Coefficient multiplying the imaginary unit in the left Riccati factor. -/
def jointRiccatiLeftCoefficient (d : H) (r : H → ℂ) (x : H) : ℂ :=
  1+2*r x-jointAxialMean d r x

theorem differentiableOn_jointRiccatiLeftCoefficient [ProperSpace H] {U : Set H} (hU : IsOpen U)
    {d : H} (hShift : ∀ x ∈ U, ∀ s : ℝ, x+(s : ℂ) • d ∈ U)
    {r : H → ℂ} (hr : DifferentiableOn ℂ r U) :
    DifferentiableOn ℂ (jointRiccatiLeftCoefficient d r) U := by
  have hTwo : DifferentiableOn ℂ (fun _ : H => (2 : ℂ)) U := differentiableOn_const _
  have hOne : DifferentiableOn ℂ (fun _ : H => (1 : ℂ)) U := differentiableOn_const _
  unfold jointRiccatiLeftCoefficient
  simpa only [Pi.sub_def, Pi.add_def, Pi.mul_def] using
    (hOne.add (hTwo.mul hr)).sub (differentiableOn_jointAxialMean hU hShift hr)

theorem jointRiccatiLeftCoefficient_periodic {U : Set H} {d : H}
    (hShift : ∀ x ∈ U, ∀ s : ℝ, x+(s : ℂ) • d ∈ U)
    {r : H → ℂ} (hrP : ∀ x ∈ U, r (x+d) = r x) {x : H} (hx : x ∈ U) :
    jointRiccatiLeftCoefficient d r (x+d) = jointRiccatiLeftCoefficient d r x := by
  have hm := jointAxialMean_axialShift hShift hrP hx 1
  simp only [Complex.ofReal_one,one_smul] at hm
  simp only [jointRiccatiLeftCoefficient,hrP x hx,hm]

/-- The coefficient's positive margin is stable under a uniform
Riccati correction and an upper bound on the reference average. -/
theorem jointRiccatiLeftCoefficient_re_ge {U : Set H} {d : H}
    (hShift : ∀ x ∈ U, ∀ s : ℝ, x+(s : ℂ) • d ∈ U)
    {r v : H → ℂ} (hr : ContinuousOn r U) (hv : ContinuousOn v U)
    {x : H} (hx : x ∈ U) {c M e : ℝ} (hvRe : c ≤ (v x).re)
    (hvMean : (jointAxialMean d v x).re ≤ M) (hCorrection : ∀ y ∈ U, ‖r y-v y‖ ≤ e) :
    1+2*c-M-3*e ≤ (jointRiccatiLeftCoefficient d r x).re := by
  have hR := (abs_le.mp ((Complex.abs_re_le_norm (r x-v x)).trans (hCorrection x hx))).1
  have hMean := (abs_le.mp ((Complex.abs_re_le_norm
    (jointAxialMean d r x-jointAxialMean d v x)).trans
    (norm_jointAxialMean_sub_le hShift hr hv hx hCorrection))).2
  rw [Complex.sub_re] at hR hMean
  have hTwoRe : (2 : ℂ).re = 2 := by norm_num
  have hTwoIm : (2 : ℂ).im = 0 := by norm_num
  simp only [jointRiccatiLeftCoefficient,Complex.sub_re,Complex.add_re,Complex.one_re,
    Complex.mul_re,hTwoRe,hTwoIm,zero_mul,sub_zero]
  linarith

end PeriodicAcoustic.Class20
