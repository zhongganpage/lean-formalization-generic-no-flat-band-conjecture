import PeriodicAcoustic.Class70OpticalStripInverse

/-! A quantitative strip bound for the actual inverse optical extension. -/

noncomputable section

open Set

namespace PeriodicAcoustic.Class70

theorem ComplexOpticalChart.norm_inverse_sub_real_le {J : ℝ → ℝ}
    {C : AxialOpticalChart J} {A : ℂ → ℂ} {a b : ℝ}
    (D : ComplexOpticalChart C A a b) (hb : 0 < b) {m : ℝ} (hm : 0 < m)
    (hA : ∀ y ∈ opticalStrip a, m ≤ (A y).re) {z : ℂ} (hz : z ∈ opticalStrip b) :
    ‖D.inverse z-(C.map.symm z.re : ℂ)‖ ≤ |z.im|/m := by
  have hCap (y : ℂ) (hy : y ∈ opticalStrip b) : ‖(A (D.inverse y))⁻¹‖ ≤ m⁻¹ := by
    rw [norm_inv]
    apply inv_anti₀ hm
    exact (hA _ (D.inverse_into hy)).trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have h := (convex_opticalStrip b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y hy => (D.inverse_deriv y hy).hasDerivWithinAt) hCap (ofReal_mem_opticalStrip hb z.re) hz
  have hd : ‖z-(z.re : ℂ)‖ = |z.im| := by
    rw [← dist_eq_norm,Complex.dist_eq_re_im,Complex.ofReal_re,Complex.ofReal_im,sub_self,
      zero_pow two_ne_zero,zero_add,sub_zero,Real.sqrt_sq_eq_abs]
  simpa only [D.inverse_real,hd,← div_eq_inv_mul] using h

theorem ComplexOpticalChart.abs_im_inverse_le {J : ℝ → ℝ}
    {C : AxialOpticalChart J} {A : ℂ → ℂ} {a b : ℝ}
    (D : ComplexOpticalChart C A a b) (hb : 0 < b) {m : ℝ} (hm : 0 < m)
    (hA : ∀ y ∈ opticalStrip a, m ≤ (A y).re) {z : ℂ} (hz : z ∈ opticalStrip b) :
    |(D.inverse z).im| ≤ |z.im|/m := by
  have h : (D.inverse z - (C.map.symm z.re : ℂ)).im = (D.inverse z).im := by
    simp only [Complex.sub_im,Complex.ofReal_im,sub_zero]
  rw [← h]
  exact (Complex.abs_im_le_norm _).trans (D.norm_inverse_sub_real_le hb hm hA hz)

theorem ComplexOpticalChart.inverse_maps_narrower_strip {J : ℝ → ℝ}
    {C : AxialOpticalChart J} {A : ℂ → ℂ} {a b : ℝ}
    (D : ComplexOpticalChart C A a b) (hb : 0 < b) {m : ℝ} (hm : 0 < m)
    (hA : ∀ y ∈ opticalStrip a, m ≤ (A y).re) {d w : ℝ} (hd : d ≤ b) (hw : d ≤ m*w) :
    MapsTo D.inverse (opticalStrip d) (opticalStrip w) := by
  intro z hz
  have hmarg := abs_lt.mpr hz
  have hzB : z ∈ opticalStrip b := abs_lt.mp (hmarg.trans_le hd)
  apply abs_lt.mp
  apply (D.abs_im_inverse_le hb hm hA hzB).trans_lt
  apply (div_lt_iff₀ hm).mpr
  simpa only [mul_comm w m] using hmarg.trans_le hw

end PeriodicAcoustic.Class70

