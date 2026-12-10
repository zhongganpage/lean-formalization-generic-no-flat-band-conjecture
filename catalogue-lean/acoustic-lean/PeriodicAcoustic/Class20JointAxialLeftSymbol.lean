import PeriodicAcoustic.Class20AxialLeftSymbol
import PeriodicAcoustic.Class20ComplexDerivativeContinuity

/-! The left axial symbol is jointly holomorphic, and the order
estimate holds on the same complex parameter domain. -/

noncomputable section

open Set

namespace PeriodicAcoustic.Class20

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Joint one-period inverse symbol, with an independent axial
momentum parameter that is constant along each integration contour. -/
def jointAxialLeftSymbol (h : ℝ) (d : H) (a η : H → ℂ) : H → ℂ :=
  complexPeriodicFirstOrderInverse d (fun x => (a x-Complex.I*η x)/(h : ℂ))
    (fun _ => Complex.I/(h : ℂ))

/-- The joint symbol restricts to the real-line symbol on every
horizontal contour in the complex domain. -/
theorem jointAxialLeftSymbol_horizontal {U : Set H} {x d : H} (hx : x ∈ U)
    (hShift : ∀ y ∈ U, ∀ s : ℝ, y+(s : ℂ) • d ∈ U)
    {a η : H → ℂ} (ha : ContinuousOn a U) (haP : ∀ y ∈ U, a (y+d) = a y)
    (hη : ∀ y ∈ U, ∀ s : ℝ, η (y+(s : ℂ) • d) = η y) (h s : ℝ) :
    jointAxialLeftSymbol h d a η (x+(s : ℂ) • d) =
      axialLeftSymbol h (fun r : ℝ => a (x+(r : ℂ) • d)) (η x) s := by
  let line (r : ℝ) := x+(r : ℂ) • d
  let b (r : ℝ) := (a (line r)-Complex.I*η x)/(h : ℂ)
  let f (_ : ℝ) := Complex.I/(h : ℂ)
  have hLineC : Continuous line := continuous_const.add
    (Complex.continuous_ofReal.smul continuous_const)
  have hb : Continuous b :=
    ((ha.comp_continuous hLineC (fun r => hShift x hx r)).sub continuous_const).div_const _
  have hbP : Function.Periodic b 1 := fun r => by
    have he : line (r+1) = line r+d := by
      simp only [line,Complex.ofReal_add,Complex.ofReal_one,add_smul,one_smul,add_assoc]
    dsimp only [b]
    rw [he,haP (line r) (hShift x hx r)]
  unfold jointAxialLeftSymbol
  rw [complexPeriodicFirstOrderInverse_eq_horizontal]
  change periodicFirstOrderInverse
    (fun r : ℝ => (a (line s+(r : ℂ) • d)-Complex.I*η (line s+(r : ℂ) • d))/(h : ℂ))
    f 0 = periodicFirstOrderInverse b f s
  have he (r : ℝ) : line s+(r : ℂ) • d = line (r+s) := by
    simp only [line,Complex.ofReal_add,add_smul]
    abel
  have hEtaLine (r : ℝ) : η (line r) = η x := hη x hx r
  simp only [he,hEtaLine]
  exact periodicFirstOrderInverse_shift (a := b) (f := f) hb hbP s

theorem differentiableOn_jointAxialLeftSymbol [ProperSpace H] {U : Set H} (hU : IsOpen U)
    {d : H} (hShift : ∀ x ∈ U, ∀ s : ℝ, x+(s : ℂ) • d ∈ U)
    {a η : H → ℂ} (ha : DifferentiableOn ℂ a U) (hη : DifferentiableOn ℂ η U)
    {c h : ℝ} (hc : 0 < c) (hh : 0 < h)
    (hRe : ∀ x ∈ U, c ≤ (a x-Complex.I*η x).re) :
    DifferentiableOn ℂ (jointAxialLeftSymbol h d a η) U := by
  let b (x : H) := (a x-Complex.I*η x)/(h : ℂ)
  have hI : DifferentiableOn ℂ (fun _ : H => Complex.I) U := differentiableOn_const _
  have hb : DifferentiableOn ℂ b U := by
    have hInv : DifferentiableOn ℂ (fun _ : H => (h : ℂ)⁻¹) U := differentiableOn_const _
    simpa only [b, Pi.mul_def, Pi.sub_def, div_eq_mul_inv] using
      (ha.sub (hI.mul hη)).mul hInv
  have hf : DifferentiableOn ℂ (fun _ : H => Complex.I/(h : ℂ)) U :=
    differentiableOn_const _
  exact differentiableOn_complexPeriodicFirstOrderInverse_of_pos_re hU d hShift
    hb.continuousOn hf.continuousOn
    (continuousOn_fderiv_of_differentiableOn_complex hU hb)
    (continuousOn_fderiv_of_differentiableOn_complex hU hf)
    (fun x hx => (hb.differentiableAt (hU.mem_nhds hx)).hasFDerivAt)
    (fun x hx => (hf.differentiableAt (hU.mem_nhds hx)).hasFDerivAt)
    (c := c/h) (div_pos hc hh) (fun x hx => by
      rw [show (b x).re = (a x-Complex.I*η x).re/h from Complex.div_ofReal_re _ _]
      exact div_le_div_of_nonneg_right (hRe x hx) hh.le)

theorem norm_jointAxialLeftSymbol_le {U : Set H} {x d : H} (hx : x ∈ U)
    (hShift : ∀ y ∈ U, ∀ s : ℝ, y+(s : ℂ) • d ∈ U)
    {a η : H → ℂ} (ha : ContinuousOn a U) (haP : ∀ y ∈ U, a (y+d) = a y)
    (hη : ∀ y ∈ U, ∀ s : ℝ, η (y+(s : ℂ) • d) = η y)
    {c h B : ℝ} (hc : 0 < c) (hh : 0 < h) (hB : 0 ≤ B)
    (hAB : ∀ y ∈ U, ‖a y‖ ≤ B) (hRe : ∀ y ∈ U, c ≤ (a y-Complex.I*η y).re) :
    ‖jointAxialLeftSymbol h d a η x‖ ≤ (2*(1/c+(1+B/c)))/(1+|(η x).re|) := by
  let line (r : ℝ) := x+(r : ℂ) • d
  have hLineC : Continuous line := continuous_const.add
    (Complex.continuous_ofReal.smul continuous_const)
  have hAP : Function.Periodic (fun r => a (line r)) 1 := fun r => by
    have he : line (r+1) = line r+d := by
      simp only [line,Complex.ofReal_add,Complex.ofReal_one,add_smul,one_smul,add_assoc]
    change a (line (r+1)) = a (line r)
    rw [he,haP (line r) (hShift x hx r)]
  have he := jointAxialLeftSymbol_horizontal hx hShift ha haP hη h 0
  simp only [Complex.ofReal_zero,zero_smul,add_zero] at he
  rw [he]
  exact norm_axialLeftSymbol_le hh hc (ha.comp_continuous hLineC (fun r => hShift x hx r))
    hAP B hB (fun r => hAB (line r) (hShift x hx r)) (η x) (fun r => by
      have hz := hRe (line r) (hShift x hx r)
      change c ≤ (a (line r)-Complex.I*η (line r)).re at hz
      change c ≤ (a (line r)-Complex.I*η x).re
      have he : η (line r) = η x := hη x hx r
      simpa only [he] using hz) 0

end PeriodicAcoustic.Class20
