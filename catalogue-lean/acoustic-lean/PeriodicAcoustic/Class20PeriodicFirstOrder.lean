import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! The one-period integrating-factor inverse on horizontal lines,
with the same norm bound as the future-integral inverse. -/

noncomputable section

open MeasureTheory Filter Set
open scoped Interval

namespace PeriodicAcoustic.Class20

private def primitive (a : ℝ → ℂ) (t : ℝ) : ℂ := ∫ s in 0..t, a s

private theorem primitive_hasDerivAt {a : ℝ → ℂ} (ha : Continuous a) (t : ℝ) :
    HasDerivAt (primitive a) (a t) t :=
  intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable 0 t)
    ha.aestronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt

private theorem primitive_sub_eq {a : ℝ → ℂ} (ha : Continuous a) (t s : ℝ) :
    primitive a s - primitive a t = ∫ u in t..s, a u := by
  rw [sub_eq_iff_eq_add]
  exact ((intervalIntegral.integral_add_adjacent_intervals (ha.intervalIntegrable 0 t)
    (ha.intervalIntegrable t s)).symm.trans (add_comm _ _))

private theorem primitive_add_one {a : ℝ → ℂ} (ha : Continuous a) (hp : Function.Periodic a 1)
    (t : ℝ) : primitive a (t+1) = primitive a t + primitive a 1 := by
  have h : primitive a (t+1) - primitive a t = primitive a 1 := by
    rw [primitive_sub_eq ha]
    simpa only [zero_add, primitive] using hp.intervalIntegral_add_eq t 0
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

private theorem primitive_re_sub_le {a : ℝ → ℂ} (ha : Continuous a) (c : ℝ)
    (hRe : ∀ t, c ≤ (a t).re) {t s : ℝ} (hts : t ≤ s) :
    c * (s-t) ≤ (primitive a s - primitive a t).re := by
  rw [primitive_sub_eq ha]
  change _ ≤ RCLike.re (K := ℂ) (∫ u in t..s, a u)
  rw [← intervalIntegral.intervalIntegral_re (ha.intervalIntegrable t s)]
  have hComp : Continuous (fun u => (a u).re) := Complex.continuous_re.comp ha
  have hI := intervalIntegral.integral_mono_on (μ := volume) hts
    (continuous_const.intervalIntegrable t s)
    (hComp.intervalIntegrable t s) (fun x _ => hRe x)
  change _ ≤ ∫ u in t..s, (a u).re
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm c] using hI

private def periodDenominator (a : ℝ → ℂ) : ℂ :=
  1 - Complex.exp (-primitive a 1)

private theorem periodDenominator_norm_ge {a : ℝ → ℂ} (ha : Continuous a)
    (c : ℝ) (hRe : ∀ t, c ≤ (a t).re) :
    1 - Real.exp (-c) ≤ ‖periodDenominator a‖ := by
  have h := primitive_re_sub_le ha c hRe (zero_le_one : (0 : ℝ) ≤ 1)
  simp only [sub_zero, mul_one, primitive, intervalIntegral.integral_same] at h
  have hExp : ‖Complex.exp (-primitive a 1)‖ ≤ Real.exp (-c) := by
    rw [Complex.norm_exp, Complex.neg_re, Real.exp_le_exp]
    exact neg_le_neg h
  have hTriangle := norm_sub_norm_le (1 : ℂ) (Complex.exp (-primitive a 1))
  rw [norm_one] at hTriangle
  exact (sub_le_sub_left hExp _).trans hTriangle

/-- The exact one-period inverse of the scalar first-order differential
expression `w' - a w`, written on a horizontal real line. -/
def periodicFirstOrderInverse (a f : ℝ → ℂ) (t : ℝ) : ℂ :=
  -(∫ s in t..t+1, Complex.exp (primitive a t - primitive a s) * f s) / periodDenominator a

theorem periodicFirstOrderInverse_zero (a f : ℝ → ℂ) :
    periodicFirstOrderInverse a f 0 =
      -(∫ s in 0..1, Complex.exp (-(∫ u in 0..s, a u)) * f s) /
        (1 - Complex.exp (-(∫ u in 0..1, a u))) := by
  simp [periodicFirstOrderInverse, periodDenominator, primitive]

theorem periodic_periodicFirstOrderInverse {a f : ℝ → ℂ} (ha : Continuous a)
    (haP : Function.Periodic a 1) (hfP : Function.Periodic f 1) :
    Function.Periodic (periodicFirstOrderInverse a f) 1 := by
  intro t
  unfold periodicFirstOrderInverse
  congr 2
  rw [← intervalIntegral.integral_comp_add_right (d := 1) (a := t) (b := t+1)
    (f := fun s => Complex.exp (primitive a (t+1) - primitive a s) * f s)]
  apply intervalIntegral.integral_congr
  intro s _
  change Complex.exp (primitive a (t+1) - primitive a (s+1)) * f (s+1) =
    Complex.exp (primitive a t - primitive a s) * f s
  rw [primitive_add_one ha haP t, primitive_add_one ha haP s, hfP s]
  congr 2
  ring

/-- Recenter an entire real contour without changing the inverse. -/
theorem periodicFirstOrderInverse_shift {a f : ℝ → ℂ} (ha : Continuous a)
    (haP : Function.Periodic a 1) (t : ℝ) :
    periodicFirstOrderInverse (fun s => a (s+t)) (fun s => f (s+t)) 0 =
      periodicFirstOrderInverse a f t := by
  have hS (s : ℝ) : (∫ u in 0..s, a (u+t)) = primitive a (s+t) - primitive a t := by
    rw [primitive_sub_eq ha]
    simpa only [zero_add] using intervalIntegral.integral_comp_add_right (a := 0) (b := s) a t
  have hP : (∫ u in 0..1, a (u+t)) = primitive a 1 := by
    rw [hS, add_comm (1 : ℝ) t, primitive_add_one ha haP]
    ring
  rw [periodicFirstOrderInverse_zero, hP, periodicFirstOrderInverse, periodDenominator]
  congr 2
  have hNum := intervalIntegral.integral_comp_add_right (a := 0) (b := 1)
    (fun s => Complex.exp (primitive a t - primitive a s) * f s) t
  simp only [zero_add, add_comm (1 : ℝ) t] at hNum
  rw [← hNum]
  apply intervalIntegral.integral_congr
  intro s _
  change Complex.exp (-(∫ u in 0..s, a (u+t))) * f (s+t) =
    Complex.exp (primitive a t - primitive a (s+t)) * f (s+t)
  rw [hS, neg_sub]

theorem one_sub_exp_neg_integral_ne_zero {a : ℝ → ℂ} (ha : Continuous a)
    {c : ℝ} (hc : 0 < c) (hRe : ∀ t, c ≤ (a t).re) :
    1 - Complex.exp (-(∫ u in 0..1, a u)) ≠ 0 := by
  apply norm_pos_iff.mp
  exact (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc))).trans_le
    (periodDenominator_norm_ge ha c hRe)

private theorem hasDerivAt_exp_comp {g : ℝ → ℂ} {g' : ℂ} {t : ℝ} (h : HasDerivAt g g' t) :
    HasDerivAt (fun s => Complex.exp (g s)) (Complex.exp (g t) * g') t :=
  (Complex.hasDerivAt_exp (g t)).comp t h

theorem hasDerivAt_periodicFirstOrderInverse {a f : ℝ → ℂ}
    (ha : Continuous a) (hf : Continuous f) (haP : Function.Periodic a 1)
    (hfP : Function.Periodic f 1) (c : ℝ) (hc : 0 < c) (hRe : ∀ t, c ≤ (a t).re) (t : ℝ) :
    HasDerivAt (periodicFirstOrderInverse a f) (a t * periodicFirstOrderInverse a f t + f t) t := by
  let A := primitive a
  let g (u : ℝ) := Complex.exp (-A u) * f u
  let G := primitive g
  let δ := periodDenominator a
  have hδ : δ ≠ 0 := by
    apply norm_pos_iff.mp
    exact (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc))).trans_le
      (periodDenominator_norm_ge ha c hRe)
  have hAc : Continuous A := continuous_iff_continuousAt.mpr
    (fun x => (primitive_hasDerivAt ha x).continuousAt)
  have hg : Continuous g := (Complex.continuous_exp.comp hAc.neg).mul hf
  have hgP (u : ℝ) : g (u+1) = Complex.exp (-A 1) * g u := by
    dsimp only [g,A]
    rw [primitive_add_one ha haP, hfP u, neg_add, Complex.exp_add]
    ring
  have hShape (u : ℝ) :
      periodicFirstOrderInverse a f u = -(Complex.exp (A u) * (G (u+1)-G u)) / δ := by
    unfold periodicFirstOrderInverse
    rw [primitive_sub_eq hg]
    congr 2
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    simp only [g,A,sub_eq_add_neg,Complex.exp_add]
    ring
  have hG₁ : HasDerivAt (fun u : ℝ => G (u+1)) (g (t+1)) t := by
    have hId : HasDerivAt (fun u : ℝ => u+1) 1 t := (hasDerivAt_id t).add_const 1
    simpa only [Function.comp_def, one_smul, G] using
      (primitive_hasDerivAt hg (t+1)).scomp t hId
  have hG₀ : HasDerivAt G (g t) t := primitive_hasDerivAt hg t
  have hA := hasDerivAt_exp_comp (primitive_hasDerivAt ha t)
  have hD := ((hA.mul (hG₁.sub hG₀)).neg.div_const δ)
  have hMul : Complex.exp (A t) * g t = f t := by
    dsimp only [g]
    rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  have hShift : Complex.exp (A t) * (g (t+1)-g t) = -δ * f t := by
    rw [hgP, mul_sub, mul_left_comm, hMul]
    dsimp only [δ, periodDenominator, A]
    ring
  have hEq : -(Complex.exp (A t) * a t * (G (t+1)-G t) +
      Complex.exp (A t) * (g (t+1)-g t)) / δ =
      a t * periodicFirstOrderInverse a f t + f t := by
    rw [hShape, hShift]
    field_simp [hδ]
    ring
  rw [← hEq, show periodicFirstOrderInverse a f = _ from funext hShape]
  exact hD

private theorem integral_exp_decay {c t : ℝ} (hc : 0 < c) :
    (∫ s in t..t+1, Real.exp (-c * (s-t))) = (1 - Real.exp (-c)) / c := by
  have hTranslate := intervalIntegral.integral_comp_add_right
    (a := 0) (b := 1) (fun s => Real.exp (-c * (s-t))) t
  simp only [zero_add, add_sub_cancel_right] at hTranslate
  rw [add_comm 1 t] at hTranslate
  rw [← hTranslate, intervalIntegral.integral_comp_mul_left _ (neg_ne_zero.mpr hc.ne')]
  simp only [mul_zero, mul_one, integral_exp, Real.exp_zero, smul_eq_mul, div_eq_mul_inv]
  ring

/-- The integrating-factor formula is a sharp bounded inverse in the
supremum norm whenever the real part of the coefficient is positive. -/
theorem norm_periodicFirstOrderInverse_le {a f : ℝ → ℂ} (ha : Continuous a)
    (c M : ℝ) (hc : 0 < c) (hM : 0 ≤ M)
    (hRe : ∀ t, c ≤ (a t).re) (hf : ∀ t, ‖f t‖ ≤ M) (t : ℝ) :
    ‖periodicFirstOrderInverse a f t‖ ≤ M/c := by
  have hPos : 0 < 1 - Real.exp (-c) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc))
  have hDen := periodDenominator_norm_ge ha c hRe
  have hNum :
      ‖∫ s in t..t+1, Complex.exp (primitive a t - primitive a s) * f s‖ ≤
        M * ((1 - Real.exp (-c))/c) := by
    rw [← integral_exp_decay (t := t) hc, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.norm_integral_le_of_norm_le (by linarith)
    · apply Eventually.of_forall
      intro s hs
      rw [norm_mul, Complex.norm_exp, Complex.sub_re]
      have hReInt := primitive_re_sub_le ha c hRe hs.1.le
      rw [Complex.sub_re] at hReInt
      have hExp : Real.exp ((primitive a t).re - (primitive a s).re) ≤
          Real.exp (-c * (s-t)) := by
        rw [Real.exp_le_exp]
        linarith
      exact (mul_le_mul hExp (hf s) (norm_nonneg _) (Real.exp_pos _).le).trans_eq
        (mul_comm _ _)
    · exact (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))).intervalIntegrable t (t+1)
  unfold periodicFirstOrderInverse
  rw [norm_div, norm_neg, div_le_iff₀ (hPos.trans_le hDen)]
  calc
    _ ≤ M * ((1-Real.exp (-c))/c) := hNum
    _ = M/c * (1-Real.exp (-c)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hDen (div_nonneg hM hc.le)

end PeriodicAcoustic.Class20
