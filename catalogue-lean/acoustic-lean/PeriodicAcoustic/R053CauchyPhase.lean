import PeriodicAcoustic.R053RealCauchy
import Mathlib.Analysis.Complex.Basic

/-! The projective phase of a real scalar Cauchy state with zero current. -/

noncomputable section

open Filter MeasureTheory

namespace PeriodicAcoustic.Remark053

def cauchyCurrent (u w : ℂ) : ℝ := u.re*w.im-u.im*w.re

/-- The doubled complex phase of a collinear Cauchy state.
Using both value and flux includes the zeros of the value. -/
def cauchyPhase (u w : ℂ) : ℂ :=
  (u^2+w^2) / ((‖u‖^2+‖w‖^2 : ℝ) : ℂ)

theorem cauchyCurrent_mul (z u w : ℂ) :
    cauchyCurrent (z*u) (z*w) = ‖z‖^2*cauchyCurrent u w := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [cauchyCurrent,Complex.mul_re,Complex.mul_im]
  ring

theorem cauchyPhase_mul (z u w : ℂ) :
    cauchyPhase (z*u) (z*w) = (z^2 / ((‖z‖^2 : ℝ) : ℂ)) * cauchyPhase u w := by
  rw [cauchyPhase,cauchyPhase,div_mul_div_comm]
  congr 1
  · ring
  · rw [norm_mul,norm_mul,mul_pow,mul_pow,← mul_add,Complex.ofReal_mul]

theorem norm_cauchyPhase_le (u w : ℂ) : ‖cauchyPhase u w‖ ≤ 1 := by
  rw [cauchyPhase,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  by_cases h : ‖u‖^2+‖w‖^2 = 0
  · simp [h]
  · apply (div_le_one (lt_of_le_of_ne (by positivity) (Ne.symm h))).mpr
    calc
      _ ≤ ‖u^2‖+‖w^2‖ := norm_add_le _ _
      _ = _ := by rw [norm_pow,norm_pow]

private theorem real_multiple_of_zero_current (c z : ℂ) (hc : c ≠ 0)
    (hz : cauchyCurrent c z = 0) : ∃ t : ℝ, z = c * (t : ℂ) := by
  have hi : (z/c).im = 0 := by
    rw [Complex.div_im,← sub_div]
    have h' : z.im*c.re-z.re*c.im = 0 := by
      dsimp only [cauchyCurrent] at hz
      linarith only [hz]
    rw [h',zero_div]
  have he : z/c = (((z/c).re : ℝ) : ℂ) :=
    Complex.ext rfl (by simpa only [Complex.ofReal_im] using hi)
  exact ⟨(z/c).re, ((div_eq_iff hc).mp he).trans (mul_comm _ _)⟩

private theorem cauchyPhase_real (a b : ℝ) (h : a ≠ 0 ∨ b ≠ 0) :
    cauchyPhase (a : ℂ) (b : ℂ) = 1 := by
  have hp : 0 < a^2+b^2 := by
    rcases h with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
  have he : (a : ℂ)^2+(b : ℂ)^2 = ((a^2+b^2 : ℝ) : ℂ) := by push_cast; rfl
  rw [cauchyPhase,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,he]
  exact div_self (Complex.ofReal_ne_zero.mpr hp.ne')

private theorem cauchyPhase_of_collinear (c u w : ℂ) (hc : c ≠ 0)
    (hu : cauchyCurrent c u = 0) (hw : cauchyCurrent c w = 0) (hn : u ≠ 0 ∨ w ≠ 0) :
    cauchyPhase u w = c^2 / ((‖c‖^2 : ℝ) : ℂ) := by
  obtain ⟨x,hx⟩ := real_multiple_of_zero_current c u hc hu
  obtain ⟨y,hy⟩ := real_multiple_of_zero_current c w hc hw
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    rcases hn with hn | hn
    · exact Or.inl fun h => hn (by simp [hx,h])
    · exact Or.inr fun h => hn (by simp [hy,h])
  rw [hx,hy,cauchyPhase_mul,cauchyPhase_real x y hxy,mul_one]

theorem norm_cauchyPhase_of_nonzero_zeroCurrent (u w : ℂ) (hn : u ≠ 0 ∨ w ≠ 0)
    (hj : cauchyCurrent u w = 0) : ‖cauchyPhase u w‖ = 1 := by
  have h (c : ℂ) (hc : c ≠ 0) : ‖c^2 / ((‖c‖^2 : ℝ) : ℂ)‖ = 1 := by
    rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr hc))
  rcases hn with hu | hw
  · rw [cauchyPhase_of_collinear u u w hu (by unfold cauchyCurrent; ring) hj (Or.inl hu)]
    exact h u hu
  · have hj' : cauchyCurrent w u = 0 := by
      unfold cauchyCurrent at hj ⊢
      linear_combination -hj
    rw [cauchyPhase_of_collinear w u w hw hj' (by unfold cauchyCurrent; ring) (Or.inr hw)]
    exact h w hw

/-- The two parallel real Cauchy systems are the real and imaginary parts
of one complex scalar orbit. -/
structure ComplexCauchyPair (a b : ℝ → ℝ) (u w : ℝ → ℂ) : Prop where
  realPart : RealCauchyPair a b (fun t => (u t).re) (fun t => (w t).re)
  imagPart : RealCauchyPair a b (fun t => (u t).im) (fun t => (w t).im)

theorem ComplexCauchyPair.current_constant {a b : ℝ → ℝ} {u w : ℝ → ℂ}
    (h : ComplexCauchyPair a b u w) (s t : ℝ) :
    cauchyCurrent (u t) (w t) = cauchyCurrent (u s) (w s) :=
  realCauchy_wronskian_eq h.realPart h.imagPart s t

private theorem ComplexCauchyPair.zero_of_zero {a b : ℝ → ℝ} {u w : ℝ → ℂ}
    (h : ComplexCauchyPair a b u w) {C : ℝ} (hC : ∀ᵐ t : ℝ, |a t+b t| ≤ C)
    {s : ℝ} (hu : u s = 0) (hw : w s = 0) (t : ℝ) : u t = 0 ∧ w t = 0 := by
  have hre := realCauchy_zero_of_zero_initial h.realPart hC
    (by rw [hu,Complex.zero_re]) (by rw [hw,Complex.zero_re]) t
  have him := realCauchy_zero_of_zero_initial h.imagPart hC
    (by rw [hu,Complex.zero_im]) (by rw [hw,Complex.zero_im]) t
  exact ⟨Complex.ext hre.1 him.1,Complex.ext hre.2 him.2⟩

/-- Zero current makes the doubled phase constant, without dividing by
the value on a nodal point. -/
theorem ComplexCauchyPair.phase_constant {a b : ℝ → ℝ} {u w : ℝ → ℂ}
    (h : ComplexCauchyPair a b u w) {C : ℝ} (hC : ∀ᵐ t : ℝ, |a t+b t| ≤ C)
    (s t : ℝ) (hj : cauchyCurrent (u s) (w s) = 0) :
    cauchyPhase (u t) (w t) = cauchyPhase (u s) (w s) := by
  by_cases hz : u s = 0 ∧ w s = 0
  · obtain ⟨hu,hw⟩ := h.zero_of_zero hC hz.1 hz.2 t
    simp only [hu,hw,hz.1,hz.2]
  have hn : u s ≠ 0 ∨ w s ≠ 0 := not_and_or.mp hz
  have ht : u t ≠ 0 ∨ w t ≠ 0 := by
    by_contra! hx
    exact hz (h.zero_of_zero hC hx.1 hx.2 s)
  have hChoice : ∃ c : ℂ, c ≠ 0 ∧ cauchyCurrent c (u s) = 0 ∧ cauchyCurrent c (w s) = 0 := by
    rcases hn with hu | hw
    · exact ⟨u s,hu,by unfold cauchyCurrent; ring,hj⟩
    · refine ⟨w s,hw,?_,by unfold cauchyCurrent; ring⟩
      unfold cauchyCurrent at hj ⊢
      linarith only [hj]
  obtain ⟨c,hc,hcu,hcw⟩ := hChoice
  have hsol : RealCauchyPair a b (fun t => cauchyCurrent c (u t))
      (fun t => cauchyCurrent c (w t)) := by
    convert h.imagPart.linearCombination h.realPart c.re (-c.im) using 1 <;> ext x <;>
      unfold cauchyCurrent <;> ring
  obtain ⟨hu,hw⟩ := realCauchy_zero_of_zero_initial hsol hC hcu hcw t
  rw [cauchyPhase_of_collinear c (u t) (w t) hc hu hw ht,
    cauchyPhase_of_collinear c (u s) (w s) hc hcu hcw hn]


end PeriodicAcoustic.Remark053
