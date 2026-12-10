import PeriodicAcoustic.Class70StripFourierContour

/-! Recenter the checked strip contour proof on any upper horizontal slab. -/

noncomputable section

open MeasureTheory Complex Set
open scoped Interval

namespace PeriodicAcoustic.Class30

theorem periodicUpperHalfPlane_integral_eq_shift
    (f : ℂ → ℂ) (ε s : ℝ) (hε : 0 < ε) (hs : 0 ≤ s)
    (hf : DifferentiableOn ℂ f {z : ℂ | -ε < z.im})
    (hp : ∀ z : ℂ, -ε < z.im → f (z+1) = f z) :
    (∫ x : ℝ in 0..1, f (x : ℂ)) = ∫ x : ℝ in 0..1, f ((x : ℂ)+(s : ℂ)*Complex.I) := by
  let c : ℂ := ((s/2 : ℝ) : ℂ)*Complex.I
  let w : ℝ := s/2+ε
  let F : ℂ → ℂ := fun z => f (z+c)
  have hmap : MapsTo (fun z : ℂ => z+c) {z : ℂ | |z.im| < w} {z : ℂ | -ε < z.im} := by
    intro z hz
    have hImag : (z+c).im = z.im+s/2 := by simp [c,Complex.add_im,Complex.mul_im]
    change -ε < (z+c).im
    rw [hImag]
    change |z.im| < w at hz
    have hl := (abs_lt.mp hz).1
    dsimp [w] at hl
    linarith
  have hF : DifferentiableOn ℂ F {z : ℂ | |z.im| < w} :=
    hf.comp (differentiable_id.add_const c).differentiableOn hmap
  have hFP (z : ℂ) (hz : |z.im| < w) : F (z+1) = F z := by
    change f (z+1+c) = f (z+c)
    rw [show z+1+c = z+c+1 by ring]
    exact hp (z+c) (hmap hz)
  have hnonneg : 0 ≤ s/2 := by linarith
  have hPlus : |s/2| < w := by
    rw [abs_of_nonneg hnonneg]
    dsimp [w]
    linarith
  have hMinus : |-(s/2)| < w := by simpa only [abs_neg] using hPlus
  have hL := Class70.periodicStrip_intervalIntegral_eq_shift F w (-(s/2)) hMinus hF hFP
  have hR := Class70.periodicStrip_intervalIntegral_eq_shift F w (s/2) hPlus hF hFP
  have hleft (x : ℝ) : (x : ℂ)+((-(s/2) : ℝ) : ℂ)*Complex.I+c = (x : ℂ) := by
    dsimp [c]
    push_cast
    ring
  have hright (x : ℝ) :
      (x : ℂ)+((s/2 : ℝ) : ℂ)*Complex.I+c = (x : ℂ)+(s : ℂ)*Complex.I := by
    dsimp [c]
    push_cast
    ring
  exact (by simpa only [F,hleft] using hL.symm :
    (∫ x : ℝ in 0..1, f (x : ℂ)) = ∫ x : ℝ in 0..1, F (x : ℂ)).trans
    (by simpa only [F,hright] using hR)

end PeriodicAcoustic.Class30
