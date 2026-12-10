import PeriodicAcoustic.Class97MarkedSliceMetric

/-! The normalized shape profiles in the original marked transverse coordinates. -/

noncomputable section

open UnitAddTorus
open scoped Matrix ContDiff ComplexConjugate

namespace PeriodicAcoustic.Class97

open private oneGraphPolynomial_eq from PeriodicAcoustic.Class97GraphExampleDerivative

def graphProfilePoint (x : ℝ) : Cell := torusProjection ![0,x,0]

def graphProfileP (r x : ℝ) : ℂ :=
  oneGraphPolynomial r (graphProfilePoint x)

theorem graphProfileP_eq (r x : ℝ) :
    graphProfileP r x = 1 - (r : ℂ) * fourier 1 (x : UnitAddCircle) :=
  oneGraphPolynomial_eq r (graphProfilePoint x)

theorem graphProfileP_periodic (r : ℝ) : Function.Periodic (graphProfileP r) 1 := by
  intro x
  simp only [graphProfileP_eq, AddCircle.coe_add, AddCircle.coe_period, add_zero]

theorem graphProfileP_smooth (r : ℝ) : ContDiff ℝ ∞ (graphProfileP r) := by
  change ContDiff ℝ ∞ (fun x => graphProfileP r x)
  simp_rw [graphProfileP_eq, fourier_coe_apply]
  apply contDiff_const.sub
  apply contDiff_const.mul
  exact Complex.contDiff_exp.comp ((contDiff_const.mul Complex.ofRealCLM.contDiff).div_const _)

theorem graphProfileP_ne_zero (r : ℝ) (hr : |r| < 1) (x : ℝ) :
    graphProfileP r x ≠ 0 :=
  Complex.slitPlane_ne_zero (smallGraphPolynomial_slitPlane (by simpa [Complex.norm_real] using hr)
    (graphProfilePoint x))

def graphProfileC (r x : ℝ) : ℝ :=
  (conj (graphProfileP r x) / graphProfileP r x).re

def graphProfileD (r x : ℝ) : ℝ :=
  (1-r^2) / Complex.normSq (graphProfileP r x) - 1

private theorem graphProfileQ_smooth (r : ℝ) :
    ContDiff ℝ ∞ (fun x => Complex.normSq (graphProfileP r x)) := by
  have hp := graphProfileP_smooth r
  have hRe : ContDiff ℝ ∞ (fun x => (graphProfileP r x).re) :=
    Complex.reCLM.contDiff.comp hp
  have hIm : ContDiff ℝ ∞ (fun x => (graphProfileP r x).im) :=
    Complex.imCLM.contDiff.comp hp
  simp only [Complex.normSq_apply]
  exact (hRe.mul hRe).add (hIm.mul hIm)

theorem graphProfileC_smooth {r : ℝ} (hr : |r| < 1) :
    ContDiff ℝ ∞ (graphProfileC r) := by
  have hp := graphProfileP_smooth r
  have hRe : ContDiff ℝ ∞ (fun x => (graphProfileP r x).re) :=
    Complex.reCLM.contDiff.comp hp
  have hIm : ContDiff ℝ ∞ (fun x => (graphProfileP r x).im) :=
    Complex.imCLM.contDiff.comp hp
  have hQ0 (x : ℝ) : Complex.normSq (graphProfileP r x) ≠ 0 :=
    (Complex.normSq_pos.mpr (graphProfileP_ne_zero r hr x)).ne'
  change ContDiff ℝ ∞ (fun x => (conj (graphProfileP r x) / graphProfileP r x).re)
  simp_rw [Complex.div_re, Complex.conj_re, Complex.conj_im]
  exact ((hRe.mul hRe).div (graphProfileQ_smooth r) hQ0).add
    ((hIm.neg.mul hIm).div (graphProfileQ_smooth r) hQ0)

theorem graphProfileD_smooth {r : ℝ} (hr : |r| < 1) :
    ContDiff ℝ ∞ (graphProfileD r) :=
  (contDiff_const.div (graphProfileQ_smooth r)
    (fun x => (Complex.normSq_pos.mpr (graphProfileP_ne_zero r hr x)).ne')).sub contDiff_const

theorem graphProfileC_bounds {r : ℝ} (hr : |r| ≤ 1/20) (x : ℝ) :
    3/4 ≤ graphProfileC r x ∧ graphProfileC r x ≤ 1 :=
  oneGraph_phase_real_bounds r hr (graphProfilePoint x)

def graphAspectProfile (r sign x : ℝ) : ℝ :=
  graphSliceAspectSq (3+sign) (3+sign*graphProfileC r x) (graphProfileD r x)

private theorem graphAspectParameters_pos {r sign : ℝ} (hr : |r| ≤ 1/20)
    (hSign : sign = 1 ∨ sign = -1) (x : ℝ) :
    0 < 3+sign ∧ 0 < 3+sign*graphProfileC r x := by
  obtain ⟨hlo,hhi⟩ := graphProfileC_bounds hr x
  rcases hSign with rfl|rfl <;> constructor <;> linarith

theorem graphAspectProfile_smooth (r : ℝ) (hr : |r| ≤ 1/20) (sign : ℝ)
    (hSign : sign = 1 ∨ sign = -1) :
    ContDiff ℝ ∞ (graphAspectProfile r sign) := by
  have hr' : |r| < 1 := hr.trans_lt (by norm_num)
  let a := 3+sign
  let b (x : ℝ) := 3+sign*graphProfileC r x
  let d := graphProfileD r
  have ha : 0 < a := (graphAspectParameters_pos hr hSign 0).1
  have hb (x : ℝ) : 0 < b x := (graphAspectParameters_pos hr hSign x).2
  have hB : ContDiff ℝ ∞ b := contDiff_const.add (contDiff_const.mul (graphProfileC_smooth hr'))
  have hD := graphProfileD_smooth hr'
  have hA : ContDiff ℝ ∞ (fun x => graphSliceAxial a (b x) (d x)) :=
    (contDiff_const.add hB).add (hB.mul (hD.pow 2))
  have hA0 (x : ℝ) : graphSliceAxial a (b x) (d x) ≠ 0 :=
    (add_pos_of_pos_of_nonneg (add_pos ha (hb x)) (mul_nonneg (hb x).le (sq_nonneg _))).ne'
  have hS : ContDiff ℝ ∞ (fun x => graphSliceSchur a (b x) (d x)) :=
    (contDiff_const.add hB).sub (((hB.mul hD).pow 2).div hA hA0)
  exact ((contDiff_const.add hB).add contDiff_const).div hS
    (fun x => (graphSliceSchur_pos a (b x) (d x) ha (hb x)).ne')

theorem graphAspectProfile_pos (r : ℝ) (hr : |r| ≤ 1/20) (sign : ℝ)
    (hSign : sign = 1 ∨ sign = -1) (x : ℝ) :
    0 < graphAspectProfile r sign x := by
  obtain ⟨ha,hb⟩ := graphAspectParameters_pos hr hSign x
  exact div_pos (by positivity : 0 < (3+sign)+(3+sign*graphProfileC r x)+2)
    (graphSliceSchur_pos _ _ _ ha hb)

theorem graphAspectProfile_periodic (r sign : ℝ) :
    Function.Periodic (graphAspectProfile r sign) 1 := by
  intro x
  simp only [graphAspectProfile, graphProfileC, graphProfileD, graphProfileP_periodic r x]

theorem graphAspectProfile_strict (r : ℝ) (hr : |r| ≤ 1/20) (x : ℝ) :
    graphAspectProfile r 1 x < graphAspectProfile r (-1) x := by
  obtain ⟨hc,hc'⟩ := oneGraph_aspectSq_separated r hr (graphProfilePoint x)
  rw [oneGraphHeight_derivative r (hr.trans_lt (by norm_num))] at hc hc'
  have h1 : graphAspectProfile r 1 x < 7/5 := by
    simpa [graphAspectProfile, graphProfileC, graphProfileD, graphProfileP, Complex.normSq_eq_norm_sq,
      show (3+1 : ℝ) = 4 by norm_num] using hc
  have h2 : 7/5 < graphAspectProfile r (-1) x := by
    simpa [graphAspectProfile, graphProfileC, graphProfileD, graphProfileP, Complex.normSq_eq_norm_sq,
      ← sub_eq_add_neg, show (3-1 : ℝ) = 2 by norm_num] using hc'
  exact h1.trans h2

theorem literalGraphAspect_eq_profile (r : ℝ) (hr : |r| ≤ 1/20)
    (h : Cell → ℝ) (hh : TransverseFunction h) (hpos : ∀ x, 0 < h x)
    (x : Cell) (y sign : ℝ) (hTrans : x 1 = (y : UnitAddCircle)) (hSign : sign = 1 ∨ sign = -1)
    (hPhase : fourier 1 (x 0) = (sign : ℂ)) :
    transverseSchurAspectSq (literalGraphTensor r h) x = graphAspectProfile r sign y := by
  have hp : oneGraphPolynomial r x = graphProfileP r y := by
    simp only [oneGraphPolynomial_eq, hTrans, graphProfileP_eq]
  have h := literalGraphTensor_aspect_at_sign r hr h hh hpos x sign hSign hPhase
  rw [oneGraphHeight_derivative _ (hr.trans_lt (by norm_num)), hp] at h
  simpa only [graphAspectProfile, graphProfileC, graphProfileD, Complex.normSq_eq_norm_sq] using h

end PeriodicAcoustic.Class97
