import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-! A real periodic angular lift cannot coincide with the affine phase of
unity winding required by the first hypothetical affine reflection of Class 97. -/

open Set

namespace PeriodicAcoustic.Class97

theorem periodicLift_ne_affineWinding (g : ℝ → ℝ) (hg : Continuous g)
    (hp : Function.Periodic g 1) (a : ℝ) :
    ¬ ∀ t : ℝ, (g t : UnitAddCircle) = ((a - t : ℝ) : UnitAddCircle) := by
  intro h
  let d (t : ℝ) := g t - (a - t)
  have hi (t : ℝ) : ∃ m : ℤ, (m : ℝ) = d t := by
    have ht : ((d t : ℝ) : UnitAddCircle) = 0 := by
      rw [show d t = g t - (a - t) from rfl, AddCircle.coe_sub, h t, sub_self]
    simpa only [zsmul_eq_mul, mul_one] using ((AddCircle.coe_eq_zero_iff (1 : ℝ)).mp ht)
  obtain ⟨n, hn⟩ := hi 0
  have hg1 : g 1 = g 0 := by simpa only [zero_add] using hp 0
  have h1 : d 1 = d 0 + 1 := by
    simp only [d, hg1]
    ring
  have hc : Continuous d := hg.sub (continuous_const.sub continuous_id)
  obtain ⟨t, _, ht⟩ := (intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hc.continuousOn)
    (show d 0 + 1 / 2 ∈ Icc (d 0) (d 1) from ⟨by linarith, by linarith only [h1]⟩)
  obtain ⟨m, hm⟩ := hi t
  have hx : ((m - n : ℤ) : ℝ) = 1 / 2 := by
    push_cast
    linarith only [hn, ht, hm]
  have hpos : 0 < m - n := by
    exact_mod_cast (show (0 : ℝ) < ((m - n : ℤ) : ℝ) by rw [hx]; norm_num)
  have hsmall : m - n < 1 := by
    exact_mod_cast (show ((m - n : ℤ) : ℝ) < 1 by rw [hx]; norm_num)
  omega

theorem periodicLift_fourier_ne_affineWinding (g : ℝ → ℝ) (hg : Continuous g)
    (hp : Function.Periodic g 1) (a : ℝ) :
    ¬ ∀ t : ℝ, fourier 1 (g t : UnitAddCircle) = fourier 1 ((a - t : ℝ) : UnitAddCircle) := by
  intro h
  apply periodicLift_ne_affineWinding g hg hp a
  intro t
  apply AddCircle.injective_toCircle (one_ne_zero : (1 : ℝ) ≠ 0)
  exact Subtype.val_injective (by simpa only [fourier_one] using h t)

/-- The sign used by the ratio of the literal axial coefficients. -/
theorem periodicLift_fourier_ne_affineWinding_pos (g : ℝ → ℝ) (hg : Continuous g)
    (hp : Function.Periodic g 1) (a : ℝ) :
    ¬ ∀ t : ℝ, fourier 1 (g t : UnitAddCircle) = fourier 1 ((t - a : ℝ) : UnitAddCircle) := by
  intro h
  apply periodicLift_ne_affineWinding (fun t => -g t) hg.neg (fun t => congrArg Neg.neg (hp t)) a
  intro t
  have hc : (g t : UnitAddCircle) = ((t - a : ℝ) : UnitAddCircle) := by
    apply AddCircle.injective_toCircle (one_ne_zero : (1 : ℝ) ≠ 0)
    exact Subtype.val_injective (by simpa only [fourier_one] using h t)
  simpa only [← AddCircle.coe_neg, neg_sub] using congrArg Neg.neg hc

end PeriodicAcoustic.Class97
