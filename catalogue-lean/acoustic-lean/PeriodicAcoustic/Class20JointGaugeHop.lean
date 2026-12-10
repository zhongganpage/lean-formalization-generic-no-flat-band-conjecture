import PeriodicAcoustic.Class20JointRiccatiPrimitive
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.MeanValue

/-! The jointly holomorphic primitive gives uniformly bounded
gauge contributions on retained momentum hops. -/

noncomputable section

open Set Metric
open scoped Interval

namespace PeriodicAcoustic.Class20

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Uniform primitive bound from the supremum norm of the root. -/
theorem norm_jointRiccatiPrimitive_le {U : Set H} {d : H} {x : H} (hx : x ∈ U)
    (hShift : ∀ x ∈ U, ∀ s : ℝ, x+(s : ℂ) • d ∈ U)
    {r : H → ℂ} {B : ℝ} (hR : ∀ y ∈ U, ‖r y‖ ≤ B) :
    ‖jointRiccatiPrimitive d r x‖ ≤ 2*B := by
  have hMean : ‖jointAxialMean d r x‖ ≤ B := by
    unfold jointAxialMean
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := 1) (f := fun t : ℝ => r (x+(t : ℂ) • d))
      (fun t _ => hR _ (hShift x hx t))
    simpa only [sub_zero,abs_one,mul_one] using h
  unfold jointRiccatiPrimitive
  have hInt := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := 1) (C := 2*B)
    (f := fun t : ℝ => (t : ℂ)*(r (x+(t : ℂ) • d)-jointAxialMean d r x))
    (fun t ht => by
      rw [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
      have hT : ‖(t : ℂ)‖ ≤ 1 := by
        simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1.le] using ht.2
      rw [norm_mul]
      calc
        _ ≤ 1*(B+B) := mul_le_mul hT
          ((norm_sub_le _ _).trans (add_le_add (hR _ (hShift x hx t)) hMean))
          (norm_nonneg _) zero_le_one
        _ = _ := by ring)
  simpa only [sub_zero,abs_one,mul_one] using hInt

theorem norm_fderiv_jointRiccatiPrimitive_le [ProperSpace H]
    {U : Set H} (hU : IsOpen U) {d : H}
    (hShift : ∀ x ∈ U, ∀ s : ℝ, x+(s : ℂ) • d ∈ U)
    {r : H → ℂ} (hr : DifferentiableOn ℂ r U)
    {B ρ : ℝ} (hρ : 0 < ρ) (hR : ∀ y ∈ U, ‖r y‖ ≤ B)
    {x : H} (hBall : ball x ρ ⊆ U) :
    ‖fderiv ℂ (jointRiccatiPrimitive d r) x‖ ≤ (4*B)/ρ := by
  let F := jointRiccatiPrimitive d r
  have hF : DifferentiableOn ℂ F (ball x ρ) :=
    (differentiableOn_jointRiccatiPrimitive hU hShift hr).mono hBall
  have hA (y : H) (hy : y ∈ ball x ρ) : ‖F y‖ ≤ 2*B :=
    norm_jointRiccatiPrimitive_le (hBall hy) hShift hR
  have hMap : MapsTo F (ball x ρ) (closedBall (F x) (4*B)) := by
    intro y hy
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans ((add_le_add (hA y hy) (hA x (mem_ball_self hρ))).trans_eq (by ring))
  exact Complex.norm_fderiv_le_div_of_mapsTo_ball hF hMap hρ

/-- The gauge ratio on a momentum hop has a bound independent of the
semiclassical scale when the whole segment has a fixed analytic reserve. -/
theorem norm_jointRiccatiGaugeHop_le [ProperSpace H]
    {U V : Set H} (hU : IsOpen U) (hV : Convex ℝ V) {d : H}
    (hShift : ∀ x ∈ U, ∀ s : ℝ, x+(s : ℂ) • d ∈ U)
    {r : H → ℂ} (hr : DifferentiableOn ℂ r U)
    {B ρ h : ℝ} (hρ : 0 < ρ) (hh : 0 < h) (hR : ∀ y ∈ U, ‖r y‖ ≤ B)
    (hReserve : ∀ y ∈ V, ball y ρ ⊆ U)
    {x g : H} (hx : x ∈ V) (hg : x-h • g ∈ V) :
    ‖Complex.exp ((jointRiccatiPrimitive d r x-
      jointRiccatiPrimitive d r (x-h • g))/(h : ℂ))‖ ≤
      Real.exp ((4*B/ρ)*‖g‖) := by
  let F := jointRiccatiPrimitive d r
  have hMain := differentiableOn_jointRiccatiPrimitive hU hShift hr
  have hF (y : H) (hy : y ∈ V) : DifferentiableAt ℂ F y :=
    hMain.differentiableAt (hU.mem_nhds (hReserve y hy (mem_ball_self hρ)))
  have hDeriv (y : H) (hy : y ∈ V) : ‖fderiv ℂ F y‖ ≤ 4*B/ρ :=
    norm_fderiv_jointRiccatiPrimitive_le hU hShift hr hρ hR (hReserve y hy)
  have hDiff := hV.norm_image_sub_le_of_norm_fderiv_le hF hDeriv hg hx
  have hNorm : ‖(F x-F (x-h • g))/(h : ℂ)‖ ≤ (4*B/ρ)*‖g‖ := by
    rw [sub_sub_cancel,norm_smul,Real.norm_eq_abs,abs_of_pos hh] at hDiff
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
    apply (div_le_iff₀ hh).mpr
    simpa only [mul_assoc,mul_left_comm,mul_comm] using hDiff
  rw [Complex.norm_exp,Real.exp_le_exp]
  exact ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans hNorm

end PeriodicAcoustic.Class20
