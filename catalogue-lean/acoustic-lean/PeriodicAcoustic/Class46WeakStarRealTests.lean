import PeriodicAcoustic.Class46WeakStarPairing

/-! For bounded real coefficients, testing against real L¹ functions is
equivalent to the complex tests used in the resolvent comparison. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace PeriodicAcoustic.Class46

attribute [local instance] circleHaarMeasureSpace

theorem weakStar_realTests_iff_complexTests {ι : Type*} (l : Filter ι)
    (d : ι → Cell → ℝ) (hd : ∀ i, BoundedPotential (d i)) :
    (∀ φ : Cell → ℝ, Integrable φ volume →
      Tendsto (fun i => ∫ x : Cell, d i x*φ x) l (𝓝 0)) ↔
    (∀ φ : Cell → ℂ, Integrable φ volume →
      Tendsto (fun i => ∫ x : Cell, (d i x : ℂ)*φ x) l (𝓝 0)) := by
  have hIntegrable (i : ι) (φ : Cell → ℂ) (hφ : Integrable φ volume) :
      Integrable (fun x => (d i x : ℂ)*φ x) volume := by
    obtain ⟨M,hM⟩ := (hd i).bound
    exact hφ.bdd_mul (Complex.continuous_ofReal.comp_aestronglyMeasurable (hd i).measurable)
      (hM.mono fun x hx => by rwa [Complex.norm_real,Real.norm_eq_abs])
  have hRe (i : ι) (φ : Cell → ℂ) (hφ : Integrable φ volume) :
      (∫ x : Cell, (d i x : ℂ)*φ x).re = ∫ x : Cell, d i x*(φ x).re := by
    simpa only [RCLike.re_eq_complex_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero] using (integral_re (hIntegrable i φ hφ)).symm
  have hIm (i : ι) (φ : Cell → ℂ) (hφ : Integrable φ volume) :
      (∫ x : Cell, (d i x : ℂ)*φ x).im = ∫ x : Cell, d i x*(φ x).im := by
    simpa only [RCLike.im_eq_complex_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,add_zero] using (integral_im (hIntegrable i φ hφ)).symm
  constructor
  · intro h φ hφ
    have h1 := (h (fun x => (φ x).re) (Complex.reCLM.integrable_comp hφ)).ofReal
    have h2 := ((h (fun x => (φ x).im) (Complex.imCLM.integrable_comp hφ)).ofReal).mul_const Complex.I
    have he (i : ι) : (∫ x : Cell, (d i x : ℂ)*φ x) =
        ((∫ x : Cell, d i x*(φ x).re : ℝ) : ℂ) +
        ((∫ x : Cell, d i x*(φ x).im : ℝ) : ℂ)*Complex.I := by
      rw [← hRe i φ hφ,← hIm i φ hφ,Complex.re_add_im]
    simpa only [← he,zero_mul,add_zero,Complex.ofReal_zero] using h1.add h2
  · intro h φ hφ
    let v (x : Cell) : ℂ := φ x
    have hv : Integrable v volume := Complex.ofRealCLM.integrable_comp hφ
    have hr := (Complex.continuous_re.tendsto (0 : ℂ)).comp (h v hv)
    simpa only [Function.comp_def,hRe _ v hv,v,Complex.ofReal_re,Complex.zero_re] using hr

end PeriodicAcoustic.Class46
