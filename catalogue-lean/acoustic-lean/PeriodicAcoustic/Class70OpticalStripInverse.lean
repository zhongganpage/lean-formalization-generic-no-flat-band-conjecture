import PeriodicAcoustic.Class70OpticalStripUnivalence
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Algebra.Order.Floor.Ring

/-! The image of an injective, degree-one optical chart contains a whole
horizontal strip. Its inverse on that strip is holomorphic and agrees
with the original real inverse. -/

noncomputable section

open Set Filter Metric
open scoped Topology

namespace PeriodicAcoustic.Class70

private theorem opticalForward_strictDeriv {a : ℝ} {A F : ℂ → ℂ}
    (hF : ∀ z ∈ opticalStrip a, HasDerivAt F (A z) z)
    {z : ℂ} (hz : z ∈ opticalStrip a) : HasStrictDerivAt F (A z) z := by
  have hDiff : DifferentiableOn ℂ F (opticalStrip a) :=
    fun w hw => (hF w hw).differentiableAt.differentiableWithinAt
  simpa only [(hF z hz).deriv] using
    (hDiff.analyticOnNhd (isOpen_opticalStrip a) z hz).hasStrictDerivAt

private theorem opticalForward_open_image {a : ℝ} {A F : ℂ → ℂ}
    (hF : ∀ z ∈ opticalStrip a, HasDerivAt F (A z) z)
    (hA : ∀ z ∈ opticalStrip a, (A z) ≠ 0) :
    IsOpen (F '' opticalStrip a) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x,hx,rfl⟩
  rw [← (opticalForward_strictDeriv hF hx).map_nhds_eq (hA x hx)]
  exact mem_map.mpr (Filter.mem_of_superset ((isOpen_opticalStrip a).mem_nhds hx)
    (fun _ hw => mem_image_of_mem F hw))

private theorem opticalForward_exists_image_strip {a : ℝ} (F : ℂ → ℂ)
    (hOpen : IsOpen (F '' opticalStrip a))
    (hReal : ∀ x : ℝ, (x : ℂ) ∈ F '' opticalStrip a)
    (hPer : ∀ z ∈ opticalStrip a, ∀ n : ℤ, F (z+(n : ℂ)) = F z+(n : ℂ)) :
    ∃ b > 0, opticalStrip b ⊆ F '' opticalStrip a := by
  let K := Complex.ofReal '' Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hSub : K ⊆ F '' opticalStrip a := by
    rintro _ ⟨x,_,rfl⟩
    exact hReal x
  obtain ⟨b,hb,hTube⟩ := hK.exists_thickening_subset_open hOpen hSub
  refine ⟨b,hb,?_⟩
  intro z hz
  let n : ℤ := ⌊z.re⌋
  let y := z-(n : ℂ)
  have hyRe : y.re ∈ Icc (0 : ℝ) 1 := by
    change (z.re-(n : ℂ).re) ∈ Icc 0 1
    rw [Complex.intCast_re]
    exact ⟨sub_nonneg.mpr (Int.floor_le z.re), (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one z.re)).le⟩
  have hyIm : y.im = z.im := by simp only [y,Complex.sub_im,Complex.intCast_im,sub_zero]
  have hd : dist y (y.re : ℂ) < b := by
    rw [Complex.dist_eq_re_im,Complex.ofReal_re,Complex.ofReal_im,sub_self,zero_pow two_ne_zero,
      zero_add,sub_zero,Real.sqrt_sq_eq_abs,hyIm]
    exact abs_lt.mpr hz
  have hy : y ∈ F '' opticalStrip a := hTube (mem_thickening_iff.mpr
    ⟨(y.re : ℂ),mem_image_of_mem _ hyRe,hd⟩)
  obtain ⟨x,hx,hxy⟩ := hy
  exact ⟨x+(n : ℂ), add_int_mem_opticalStrip hx n, by
    rw [hPer x hx n,hxy]; exact sub_add_cancel z _⟩

structure ComplexOpticalChart {J : ℝ → ℝ} (C : AxialOpticalChart J)
    (A : ℂ → ℂ) (a b : ℝ) where
  forward : ℂ → ℂ
  inverse : ℂ → ℂ
  forward_deriv : ∀ z ∈ opticalStrip a, HasDerivAt forward (A z) z
  inverse_deriv : ∀ z ∈ opticalStrip b, HasDerivAt inverse (A (inverse z))⁻¹ z
  forward_real : ∀ x : ℝ, forward x = (C.map x : ℂ)
  inverse_real : ∀ x : ℝ, inverse x = (C.map.symm x : ℂ)
  forward_add_int : ∀ z ∈ opticalStrip a, ∀ n : ℤ, forward (z+(n : ℂ)) = forward z+(n : ℂ)
  inverse_add_int : ∀ z ∈ opticalStrip b, ∀ n : ℤ, inverse (z+(n : ℂ)) = inverse z+(n : ℂ)
  inverse_into : MapsTo inverse (opticalStrip b) (opticalStrip a)
  left_inverse : LeftInvOn inverse forward (opticalStrip a)
  right_inverse : RightInvOn inverse forward (opticalStrip b)

theorem exists_complexOpticalChart {a : ℝ} (ha : 0 < a) {J : ℝ → ℝ}
    (C : AxialOpticalChart J) (A : ℂ → ℂ)
    (hAna : AnalyticOnNhd ℂ A (opticalStrip a))
    (hPos : ∀ z ∈ opticalStrip a, 0 < (A z).re)
    (hPer : ∀ z ∈ opticalStrip a, ∀ n : ℤ, A (z+(n : ℂ)) = A z)
    (hReal : ∀ x : ℝ, A x = (J x : ℂ)) :
    ∃ b > 0, Nonempty (ComplexOpticalChart C A a b) := by
  obtain ⟨F,h₀,hF⟩ := exists_opticalStripPrimitive hAna.differentiableOn
  have hFreal := opticalForward_agrees_real ha C hReal h₀ hF
  have hFI (n : ℤ) : F (n : ℂ) = (n : ℂ) := by
    simpa only [Complex.ofReal_intCast,C.map_int] using hFreal (n : ℝ)
  have hFper (z : ℂ) (hz : z ∈ opticalStrip a) (n : ℤ) :=
    opticalForward_add_int ha hPer hF h₀ hFI hz n
  have hA₀ (z : ℂ) (hz : z ∈ opticalStrip a) : A z ≠ 0 := by
    intro he
    have hp := hPos z hz
    simp only [he,Complex.zero_re,lt_self_iff_false] at hp
  have hFimage (x : ℝ) : (x : ℂ) ∈ F '' opticalStrip a :=
    ⟨(C.map.symm x : ℂ),ofReal_mem_opticalStrip ha _, by
      rw [hFreal,C.map.apply_symm_apply]⟩
  obtain ⟨b,hb,hB⟩ := opticalForward_exists_image_strip F
    (opticalForward_open_image hF hA₀) hFimage hFper
  let G := Function.invFunOn F (opticalStrip a)
  have hInj := opticalForward_injOn hF hPos
  have hLeft : LeftInvOn G F (opticalStrip a) := hInj.leftInvOn_invFunOn
  have hSurj : SurjOn F (opticalStrip a) (opticalStrip b) := hB
  have hRight : RightInvOn G F (opticalStrip b) := hSurj.rightInvOn_invFunOn
  have hGinto : MapsTo G (opticalStrip b) (opticalStrip a) := hSurj.mapsTo_invFunOn
  refine ⟨b,hb,⟨F,G,hF,?_,hFreal,?_,hFper,?_,hGinto,hLeft,hRight⟩⟩
  · intro z hz
    have hx := hGinto hz
    have hStrict := opticalForward_strictDeriv hF hx
    have hEventually : ∀ᶠ y in 𝓝 (G z), G (F y) = y := by
      filter_upwards [(isOpen_opticalStrip a).mem_nhds hx] with y hy
      exact hLeft hy
    simpa only [hRight hz] using
      (hStrict.to_local_left_inverse (hA₀ _ hx) hEventually).hasDerivAt
  · intro x
    have he : F (C.map.symm x : ℂ) = (x : ℂ) := by
      rw [hFreal,C.map.apply_symm_apply]
    rw [← he]
    exact hLeft (ofReal_mem_opticalStrip ha _)
  · intro z hz n
    have hzn := add_int_mem_opticalStrip hz n
    apply hInj (hGinto hzn) (add_int_mem_opticalStrip (hGinto hz) n)
    rw [hRight hzn,hFper _ (hGinto hz) n,hRight hz]

end PeriodicAcoustic.Class70

