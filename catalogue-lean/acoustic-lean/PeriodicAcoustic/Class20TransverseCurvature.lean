import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Exact directional curvature of the norm of a positive binary
quadratic form, with a quantitative bound on a fixed annulus. -/

noncomputable section

open Filter
open scoped Topology

namespace PeriodicAcoustic.Class20

/-- Real quadratic form of one symmetric transverse layer. -/
def transverseQuadratic (a b c : ℝ) (x : ℝ × ℝ) : ℝ :=
  a*x.1^2+2*b*x.1*x.2+c*x.2^2

private def transversePolar (a b c : ℝ) (x u : ℝ × ℝ) : ℝ :=
  a*x.1*u.1+b*(x.1*u.2+x.2*u.1)+c*x.2*u.2

/-- Restricting a transverse norm to a real direction gives an explicit
strictly positive second derivative when the direction is transverse. -/
theorem hasDerivAt_deriv_transverseNorm_line (a b c : ℝ) (x u : ℝ × ℝ)
    (hx : 0 < transverseQuadratic a b c x) :
    HasDerivAt (deriv (fun t : ℝ => Real.sqrt (transverseQuadratic a b c (x+t • u))))
      ((a*c-b^2)*(x.1*u.2-x.2*u.1)^2/(Real.sqrt (transverseQuadratic a b c x))^3) 0 := by
  let A := transverseQuadratic a b c x
  let B := transversePolar a b c x u
  let C := transverseQuadratic a b c u
  let P (t : ℝ) := A+2*B*t+C*t^2
  have hExpand (t : ℝ) : transverseQuadratic a b c (x+t • u) = P t := by
    change a*(x.1+t*u.1)^2+2*b*(x.1+t*u.1)*(x.2+t*u.2)+c*(x.2+t*u.2)^2 = P t
    simp only [transverseQuadratic,transversePolar,A,B,C,P]
    ring
  have hP (t : ℝ) : HasDerivAt P (2*(B+C*t)) t := by
    have hT : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
    have hLin : HasDerivAt (fun s : ℝ => A+2*B*s) (2*B) t := by
      simpa only [mul_one] using (hT.const_mul (2*B)).const_add A
    have hPow : HasDerivAt (fun s : ℝ => s^2) (2*t) t := by
      simpa [Pi.pow_def] using hT.pow 2
    have hSq := hPow.const_mul C
    change HasDerivAt (fun s : ℝ => A+2*B*s+C*s^2) _ t
    rw [show 2*(B+C*t) = 2*B+C*(2*t) by ring]
    simpa only [Pi.add_def] using hLin.add hSq
  have hP0 : P 0 = A := by simp [P]
  have hPPos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < P t := by
    have hCont : Continuous P := continuous_iff_continuousAt.mpr (fun t => (hP t).continuousAt)
    exact (hCont.continuousAt.tendsto.eventually_const_lt (show 0 < P 0 by rw [hP0]; exact hx))
  let g (t : ℝ) := (B+C*t)/Real.sqrt (P t)
  have hFirst : deriv (fun t : ℝ => Real.sqrt (P t)) =ᶠ[𝓝 0] g := by
    filter_upwards [hPPos] with t ht
    rw [((hP t).sqrt ht.ne').deriv]
    change 2*(B+C*t)/(2*Real.sqrt (P t)) = (B+C*t)/Real.sqrt (P t)
    ring
  have hSpos : 0 < Real.sqrt A := Real.sqrt_pos.2 hx
  have hSqrt : HasDerivAt (fun t : ℝ => Real.sqrt (P t)) (B/Real.sqrt A) 0 := by
    have hd := (hP (0 : ℝ)).sqrt ((show 0 < P 0 by rw [hP0]; exact hx).ne')
    rw [hP0] at hd
    convert hd using 1
    simp only [mul_zero,add_zero]
    ring
  have hNum : HasDerivAt (fun t : ℝ => B+C*t) C 0 := by
    simpa only [mul_one,id_eq] using ((hasDerivAt_id (0 : ℝ)).const_mul C).const_add B
  have hg0 : HasDerivAt g ((C*Real.sqrt A-B*(B/Real.sqrt A))/(Real.sqrt A)^2) 0 := by
    have hNonzero : Real.sqrt (P 0) ≠ 0 := by rw [hP0]; exact hSpos.ne'
    simpa only [g,hP0,mul_zero,add_zero,Pi.div_def] using hNum.div hSqrt hNonzero
  have hScalar :
      (C*Real.sqrt A-B*(B/Real.sqrt A))/(Real.sqrt A)^2 =
      (A*C-B^2)/(Real.sqrt A)^3 := by
    field_simp [hSpos.ne']
    have hSq := Real.sq_sqrt hx.le
    linear_combination C*hSq
  have hDet : A*C-B^2 = (a*c-b^2)*(x.1*u.2-x.2*u.1)^2 := by
    simp only [A,B,C,transverseQuadratic,transversePolar]
    ring
  rw [hScalar,hDet] at hg0
  have he : (fun t : ℝ => Real.sqrt (transverseQuadratic a b c (x+t • u))) =
      fun t => Real.sqrt (P t) := by
    funext t
    rw [hExpand]
  rw [he]
  exact hg0.congr_of_eventuallyEq hFirst

/-- A determinant lower bound and an annular upper bound give uniform
positive curvature in directions separated from the radial line. -/
theorem transverseNorm_line_secondDerivative_lower (a b c : ℝ) (x u : ℝ × ℝ)
    (hx : 0 < transverseQuadratic a b c x) {D M w : ℝ}
    (hD : 0 < D) (hDet : D ≤ a*c-b^2) (hM : transverseQuadratic a b c x ≤ M)
    (hw : 0 < w) (hCross : w ≤ |x.1*u.2-x.2*u.1|) :
    0 < D*w^2/(Real.sqrt M)^3 ∧
      D*w^2/(Real.sqrt M)^3 ≤
        deriv (deriv (fun t : ℝ => Real.sqrt (transverseQuadratic a b c (x+t • u)))) 0 := by
  have hMp : 0 < M := hx.trans_le hM
  rw [(hasDerivAt_deriv_transverseNorm_line a b c x u hx).deriv]
  refine ⟨by positivity,?_⟩
  have hCrossSq : w^2 ≤ (x.1*u.2-x.2*u.1)^2 := by
    nlinarith [sq_abs (x.1*u.2-x.2*u.1)]
  have hRoot := Real.sqrt_le_sqrt hM
  have hNum : D*w^2 ≤ (a*c-b^2)*(x.1*u.2-x.2*u.1)^2 :=
    mul_le_mul hDet hCrossSq (sq_nonneg w) (hD.le.trans hDet)
  have hDen : (Real.sqrt (transverseQuadratic a b c x))^3 ≤ (Real.sqrt M)^3 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hRoot _
  exact div_le_div₀ (mul_nonneg (hD.le.trans hDet) (sq_nonneg _)) hNum (by positivity) hDen

end PeriodicAcoustic.Class20
