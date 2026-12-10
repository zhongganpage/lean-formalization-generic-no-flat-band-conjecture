import PeriodicAcoustic.R068LocalQuadraticType
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! A real-smooth choice of square-root germ with a global smooth extension.
The cutoff keeps the real part of its argument strictly positive. -/

noncomputable section

open Filter
open scoped Topology

namespace PeriodicAcoustic.Remark068

private def positiveCoordinate (x : ℝ) : ℝ :=
  let t := Real.smoothTransition (4*x-1)
  t*x + (1-t)

private theorem positiveCoordinate_pos (x : ℝ) : 0 < positiveCoordinate x := by
  by_cases h : 4*x-1 ≤ 0
  · simp [positiveCoordinate,Real.smoothTransition.zero_of_nonpos h]
  · have hx : 0 < x := by linarith
    exact add_pos_of_pos_of_nonneg
      (mul_pos (Real.smoothTransition.pos_of_pos (lt_of_not_ge h)) hx)
      (sub_nonneg.mpr (Real.smoothTransition.le_one _))

private theorem positiveCoordinate_eq (x : ℝ) (hx : 1/2 ≤ x) :
    positiveCoordinate x = x := by
  have he : 1 ≤ 4*x-1 := by linarith
  simp [positiveCoordinate,Real.smoothTransition.one_of_one_le he]

private theorem positiveCoordinate_contDiff : ContDiff ℝ 1 positiveCoordinate := by
  unfold positiveCoordinate
  fun_prop

private def rootRadius (z : ℂ) : ℝ :=
  Real.sqrt (positiveCoordinate z.re ^ 2 + z.im^2)

private def rootRealPart (z : ℂ) : ℝ :=
  Real.sqrt ((rootRadius z + positiveCoordinate z.re)/2)

private def smoothRightHalfRoot (z : ℂ) : ℂ :=
  (rootRealPart z : ℂ) + ((z.im/(2*rootRealPart z) : ℝ) : ℂ) * Complex.I

private theorem rootRealPart_pos (z : ℂ) : 0 < rootRealPart z := by
  apply Real.sqrt_pos.mpr
  exact div_pos (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (positiveCoordinate_pos _))
    (by norm_num)

private theorem smoothRightHalfRoot_contDiff : ContDiff ℝ 1 smoothRightHalfRoot := by
  have hRe : ContDiff ℝ 1 (fun z : ℂ => positiveCoordinate z.re) :=
    positiveCoordinate_contDiff.comp Complex.reCLM.contDiff
  have hIm : ContDiff ℝ 1 (fun z : ℂ => z.im) := Complex.imCLM.contDiff
  have hRad : ContDiff ℝ 1 rootRadius := by
    apply ((hRe.pow 2).add (hIm.pow 2)).sqrt
    intro z
    exact (add_pos_of_pos_of_nonneg (sq_pos_of_pos (positiveCoordinate_pos _)) (sq_nonneg _)).ne'
  have hU : ContDiff ℝ 1 rootRealPart := by
    apply ((hRad.add hRe).div_const (2 : ℝ)).sqrt
    intro z
    exact (div_pos (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (positiveCoordinate_pos _))
      (by norm_num)).ne'
  have hV : ContDiff ℝ 1 (fun z => z.im/(2*rootRealPart z)) :=
    hIm.div ((contDiff_const : ContDiff ℝ 1 (fun _ : ℂ => (2 : ℝ))).mul hU)
      (fun z => (mul_pos zero_lt_two (rootRealPart_pos z)).ne')
  exact (Complex.ofRealCLM.contDiff.comp hU).add
    ((Complex.ofRealCLM.contDiff.comp hV).mul contDiff_const)

private theorem smoothRightHalfRoot_sq (z : ℂ) :
    smoothRightHalfRoot z ^ 2 = (positiveCoordinate z.re : ℂ) + (z.im : ℂ)*Complex.I := by
  let a := positiveCoordinate z.re
  let b := z.im
  let m := rootRadius z
  let u := rootRealPart z
  let v := b/(2*u)
  have hu : 0 < u := rootRealPart_pos z
  have hm : m^2 = a^2+b^2 := Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hu₂ : u^2 = (m+a)/2 := Real.sq_sqrt
    (div_nonneg (add_nonneg (Real.sqrt_nonneg _) (positiveCoordinate_pos _).le) (by norm_num))
  have hv₂ : v^2 = (m-a)/2 := by
    change (b/(2*u))^2 = (m-a)/2
    field_simp
    linear_combination -2 * (m-a)*hu₂ - hm
  have huv : 2*u*v = b := by
    dsimp only [v]
    field_simp
  change ((u : ℂ)+(v : ℂ)*Complex.I)^2 = (a : ℂ)+(b : ℂ)*Complex.I
  have hRe : ((u : ℂ)+(v : ℂ)*Complex.I).re = u := by simp
  have hIm : ((u : ℂ)+(v : ℂ)*Complex.I).im = v := by simp
  apply Complex.ext
  · rw [pow_two,Complex.mul_re,hRe,hIm,show ((a : ℂ)+(b : ℂ)*Complex.I).re = a by simp]
    nlinarith
  · rw [pow_two,Complex.mul_im,hRe,hIm,show ((a : ℂ)+(b : ℂ)*Complex.I).im = b by simp]
    nlinarith

private theorem smoothRightHalfRoot_sq_of_near_one (z : ℂ) (hz : 1/2 ≤ z.re) :
    smoothRightHalfRoot z ^ 2 = z := by
  rw [smoothRightHalfRoot_sq,positiveCoordinate_eq _ hz]
  exact RCLike.re_add_im z

/-- A square-root section near a nonzero value of a smooth complex
coefficient extends smoothly to the entire coordinate model. -/
theorem exists_smooth_square_root_near_nonzero
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : X → ℂ) (hB : ContDiff ℝ 1 B) (a : X) (hNe : B a ≠ 0) :
    ∃ L : X → ℂ, ContDiff ℝ 1 L ∧ ∀ᶠ x in 𝓝 a, L x^2 = B x := by
  let C : ℂ := B a ^ ((2 : ℂ)⁻¹)
  have hC : C^2 = B a := by simp [C]
  let N (x : X) := B x / B a
  have hN : ContDiff ℝ 1 N := by
    simpa only [N,div_eq_mul_inv] using hB.mul (contDiff_const (c := (B a)⁻¹))
  let L (x : X) := C * smoothRightHalfRoot (N x)
  have hL : ContDiff ℝ 1 L := contDiff_const.mul (smoothRightHalfRoot_contDiff.comp hN)
  have hN₀ : (N a).re = 1 := by simp [N,hNe]
  have hContinuity : ContinuousAt (fun x => (N x).re) a :=
    Complex.continuous_re.continuousAt.comp hN.continuous.continuousAt
  have hNear : ∀ᶠ x in 𝓝 a, 1/2 < (N x).re := hContinuity
    (Ioi_mem_nhds (by norm_num [hN₀]))
  refine ⟨L,hL,?_⟩
  filter_upwards [hNear] with x hx
  rw [show L x = C*smoothRightHalfRoot (N x) from rfl,mul_pow,hC,
    smoothRightHalfRoot_sq_of_near_one _ hx.le]
  dsimp only [N]
  field_simp

end PeriodicAcoustic.Remark068
