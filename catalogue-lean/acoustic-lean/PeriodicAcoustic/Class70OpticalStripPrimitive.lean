import Mathlib.Analysis.Complex.Convex
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-! A holomorphic primitive fixing zero on the horizontal strip used for
the periodic optical coordinates. -/

noncomputable section

open Set

namespace PeriodicAcoustic.Class70

def opticalStrip (a : ℝ) : Set ℂ := {z | -a < z.im ∧ z.im < a}

theorem isOpen_opticalStrip (a : ℝ) : IsOpen (opticalStrip a) :=
  Complex.continuous_im.isOpen_preimage _ isOpen_Ioo

theorem convex_opticalStrip (a : ℝ) : Convex ℝ (opticalStrip a) :=
  (convex_halfSpace_im_gt (-a)).inter (convex_halfSpace_im_lt a)

theorem ofReal_mem_opticalStrip {a : ℝ} (ha : 0 < a) (x : ℝ) : (x : ℂ) ∈ opticalStrip a := by
  simpa only [opticalStrip,mem_ofPred_eq,Complex.ofReal_im,neg_lt_zero] using And.intro ha ha

theorem add_int_mem_opticalStrip {a : ℝ} {z : ℂ} (hz : z ∈ opticalStrip a) (n : ℤ) :
    z+(n : ℂ) ∈ opticalStrip a := by
  simpa only [opticalStrip,mem_ofPred_eq,Complex.add_im,Complex.intCast_im,add_zero] using hz

theorem exists_opticalStripPrimitive {a : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (opticalStrip a)) :
    ∃ F : ℂ → ℂ, F 0 = 0 ∧ ∀ z ∈ opticalStrip a, HasDerivAt F (f z) z := by
  obtain ⟨G,hG⟩ := (convex_opticalStrip a).exists_forall_hasDerivWithinAt hf
  exact ⟨fun z => G z-G 0, sub_self _, fun z hz =>
    ((hG z hz).hasDerivAt ((isOpen_opticalStrip a).mem_nhds hz)).sub_const _⟩

end PeriodicAcoustic.Class70

