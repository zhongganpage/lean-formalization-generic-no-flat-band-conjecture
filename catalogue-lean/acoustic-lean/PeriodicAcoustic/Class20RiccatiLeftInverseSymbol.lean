import PeriodicAcoustic.Class20JointRiccatiMean

/-! The exact holomorphic inverse of the left Riccati factor on the
characteristic collar where its imaginary coefficient is positive. -/

noncomputable section

open Set MeasureTheory
open scoped Interval

namespace PeriodicAcoustic.Class20

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- The supremum bound for a root also bounds the left factor's
coefficient on every horizontal contour. -/
theorem norm_jointRiccatiLeftCoefficient_le {U : Set H} {d : H}
    (hShift : ∀ x ∈ U, ∀ s : ℝ, x+(s : ℂ) • d ∈ U)
    {r : H → ℂ} {x : H} (hx : x ∈ U) {B : ℝ} (hB : ∀ y ∈ U, ‖r y‖ ≤ B) :
    ‖jointRiccatiLeftCoefficient d r x‖ ≤ 1+3*B := by
  have hMean : ‖jointAxialMean d r x‖ ≤ B := by
    unfold jointAxialMean
    have he := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := 1) (f := fun t : ℝ => r (x+(t : ℂ) • d))
      (fun t _ => hB _ (hShift x hx t))
    simpa only [sub_zero,abs_one,mul_one] using he
  calc
    ‖jointRiccatiLeftCoefficient d r x‖ ≤ ‖1+2*r x‖+‖jointAxialMean d r x‖ :=
      norm_sub_le _ _
    _ ≤ (‖(1 : ℂ)‖+‖(2 : ℂ)*r x‖)+B := add_le_add (norm_add_le _ _) hMean
    _ = 1+2*‖r x‖+B := by rw [norm_one,norm_mul]; norm_num
    _ ≤ _ := by linarith [hB x hx]

/-- The source left factor has an exact analytic periodic inverse
symbol of order minus one on any collar with the stated reference
average and smallness bounds. -/
theorem exists_jointRiccatiLeftInverseSymbol [ProperSpace H]
    {U : Set H} (hU : IsOpen U) {d : H}
    (hShift : ∀ x ∈ U, ∀ s : ℝ, x+(s : ℂ) • d ∈ U)
    {r v η : H → ℂ} (hr : DifferentiableOn ℂ r U) (hv : ContinuousOn v U)
    (hη : DifferentiableOn ℂ η U)
    (hrP : ∀ x ∈ U, r (x+d) = r x)
    (hηP : ∀ x ∈ U, ∀ s : ℝ, η (x+(s : ℂ) • d) = η x)
    {h c M e τ B : ℝ} (hh : 0 < h) (hB : 0 ≤ B)
    (hBound : ∀ x ∈ U, ‖r x‖ ≤ B)
    (hvRe : ∀ x ∈ U, c ≤ (v x).re)
    (hvMean : ∀ x ∈ U, (jointAxialMean d v x).re ≤ M)
    (hCorrection : ∀ x ∈ U, ‖r x-v x‖ ≤ e)
    (hηIm : ∀ x ∈ U, -τ ≤ (η x).im)
    (hMargin : 0 < 1+2*c-M-3*e-τ) :
    ∃ C > (0 : ℝ), ∃ w : H → ℂ, DifferentiableOn ℂ w U ∧
      (∀ x ∈ U, w (x+d) = w x) ∧
      (∀ x ∈ U, ‖w x‖ ≤ C/(1+|(η x).re|)) ∧
      ∀ x ∈ U, ∀ t : ℝ,
        axialFirstOrder h
          (fun s : ℝ => η x+Complex.I*jointRiccatiLeftCoefficient d r (x+(s : ℂ) • d))
          (fun s : ℝ => w (x+(s : ℂ) • d)) t = 1 := by
  let a := jointRiccatiLeftCoefficient d r
  let c₀ := 1+2*c-M-3*e-τ
  let B₀ := 1+3*B
  let w := jointAxialLeftSymbol h d a η
  have hA : DifferentiableOn ℂ a U := differentiableOn_jointRiccatiLeftCoefficient hU hShift hr
  have hAP (x : H) (hx : x ∈ U) : a (x+d) = a x :=
    jointRiccatiLeftCoefficient_periodic hShift hrP hx
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hC (x : H) (hx : x ∈ U) : c₀ ≤ (a x-Complex.I*η x).re := by
    have he := jointRiccatiLeftCoefficient_re_ge hShift hr.continuousOn hv hx
      (hvRe x hx) (hvMean x hx) hCorrection
    change 1+2*c-M-3*e-τ ≤ (jointRiccatiLeftCoefficient d r x-Complex.I*η x).re
    simp only [Complex.sub_re,Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub]
    linarith [hηIm x hx]
  have hContour (x : H) (hx : x ∈ U) :
      Continuous (fun s : ℝ => a (x+(s : ℂ) • d)) ∧
        Function.Periodic (fun s : ℝ => a (x+(s : ℂ) • d)) 1 := by
    refine ⟨hA.continuousOn.comp_continuous (continuous_const.add
      (Complex.continuous_ofReal.smul continuous_const)) (fun s => hShift x hx s), fun s => ?_⟩
    change a (x+((s+1 : ℝ) : ℂ) • d) = a (x+(s : ℂ) • d)
    rw [Complex.ofReal_add,Complex.ofReal_one,add_smul,one_smul,← add_assoc,hAP _ (hShift x hx s)]
  refine ⟨2*(1/c₀+(1+B₀/c₀)),by positivity,w,
    differentiableOn_jointAxialLeftSymbol hU hShift hA hη hMargin hh hC,?_ ,
    fun x hx => norm_jointAxialLeftSymbol_le hx hShift hA.continuousOn hAP hηP
      hMargin hh hB₀ (fun y hy => norm_jointRiccatiLeftCoefficient_le hShift hy hBound) hC,?_⟩
  · intro x hx
    let line (s : ℝ) := x+(s : ℂ) • d
    obtain ⟨hc,hp⟩ := hContour x hx
    have he (s : ℝ) : w (line s) = axialLeftSymbol h (fun s => a (line s)) (η x) s :=
      jointAxialLeftSymbol_horizontal hx hShift hA.continuousOn hAP hηP h s
    have h0 : line 0 = x := by simp [line]
    have h1 : line 1 = x+d := by simp [line]
    rw [← h1, ← h0, he, he]
    simpa only [zero_add] using periodic_axialLeftSymbol h hc hp (η x) 0
  · intro x hx t
    let line (s : ℝ) := x+(s : ℂ) • d
    obtain ⟨hc,hp⟩ := hContour x hx
    have he : (fun s => w (line s)) = axialLeftSymbol h (fun s => a (line s)) (η x) :=
      funext (jointAxialLeftSymbol_horizontal hx hShift hA.continuousOn hAP hηP h)
    change axialFirstOrder h (fun s => η x+Complex.I*a (line s)) (fun s => w (line s)) t = 1
    rw [he]
    exact axialLeftSymbol_equation hh hMargin hc hp (η x) (fun s => by
      simpa only [show η (line s) = η x from hηP x hx s] using hC (line s) (hShift x hx s)) t

end PeriodicAcoustic.Class20
