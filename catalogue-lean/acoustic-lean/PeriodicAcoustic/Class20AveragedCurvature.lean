import PeriodicAcoustic.Class20TransverseCurvature
import PeriodicAcoustic.Class20RealParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! The actual averaged transverse norm inherits the layerwise
directional curvature bound. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Interval Topology

namespace PeriodicAcoustic.Class20

/-- The layered characteristic norm obtained by averaging the positive
root of the transverse quadratic form over one axial period. -/
def averagedTransverseNorm (a b c : ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.sqrt (transverseQuadratic (a t) (b t) (c t) x)

private def slopeNumerator (a b c : ℝ) (x u : ℝ × ℝ) : ℝ :=
  a*x.1*u.1+b*(x.1*u.2+x.2*u.1)+c*x.2*u.2

private theorem hasDerivAt_transverseNorm_line_aux (a b c : ℝ) (x u : ℝ × ℝ) (s : ℝ)
    (hs : 0 < transverseQuadratic a b c (x+s • u)) :
    HasDerivAt (fun t : ℝ => Real.sqrt (transverseQuadratic a b c (x+t • u)))
      (slopeNumerator a b c (x+s • u) u/Real.sqrt (transverseQuadratic a b c (x+s • u))) s := by
  let X (t : ℝ) := x.1+t*u.1
  let Y (t : ℝ) := x.2+t*u.2
  have hx : HasDerivAt X u.1 s := by
    simpa only [X,mul_one,id_eq,mul_comm] using ((hasDerivAt_id s).const_mul u.1).const_add x.1
  have hy : HasDerivAt Y u.2 s := by
    simpa only [Y,mul_one,id_eq,mul_comm] using ((hasDerivAt_id s).const_mul u.2).const_add x.2
  have hx₂ : HasDerivAt (fun t => X t^2) (2*X s*u.1) s := by simpa [Pi.pow_def] using hx.pow 2
  have hy₂ : HasDerivAt (fun t => Y t^2) (2*Y s*u.2) s := by simpa [Pi.pow_def] using hy.pow 2
  have hQ : HasDerivAt (fun t => transverseQuadratic a b c (x+t • u))
      (2*slopeNumerator a b c (x+s • u) u) s := by
    have hd := ((hx₂.const_mul a).add ((hx.const_mul (2*b)).mul hy)).add (hy₂.const_mul c)
    change HasDerivAt (fun t => a*(X t)^2+2*b*X t*Y t+c*(Y t)^2)
      (2*(a*X s*u.1+b*(X s*u.2+Y s*u.1)+c*Y s*u.2)) s
    rw [show 2*(a*X s*u.1+b*(X s*u.2+Y s*u.1)+c*Y s*u.2) =
      a*(2*X s*u.1)+(2*b*u.1*Y s+2*b*X s*u.2)+c*(2*Y s*u.2) by ring]
    simpa only [Pi.add_def,Pi.mul_def] using hd
  have h := hQ.sqrt hs.ne'
  convert h using 1
  ring

private theorem hasDerivAt_deriv_transverseNorm_line_at (a b c : ℝ)
    (x u : ℝ × ℝ) (s : ℝ) (hs : 0 < transverseQuadratic a b c (x+s • u)) :
    HasDerivAt (deriv (fun t : ℝ => Real.sqrt (transverseQuadratic a b c (x+t • u))))
      ((a*c-b^2)*(x.1*u.2-x.2*u.1)^2/
        (Real.sqrt (transverseQuadratic a b c (x+s • u)))^3) s := by
  let F (t : ℝ) := Real.sqrt (transverseQuadratic a b c (x+t • u))
  have h := hasDerivAt_deriv_transverseNorm_line a b c (x+s • u) u hs
  have he : (fun t : ℝ => Real.sqrt (transverseQuadratic a b c ((x+s • u)+t • u))) =
      fun t => F (t+s) := by
    funext t
    simp only [F,add_smul,add_assoc,add_comm t s]
  rw [he, show ((x+s • u).1*u.2-(x+s • u).2*u.1)^2 =
      (x.1*u.2-x.2*u.1)^2 by
    change ((x.1+s*u.1)*u.2-(x.2+s*u.2)*u.1)^2 = _
    ring] at h
  have hf : deriv (fun t => F (t+s)) = fun t => deriv F (t+s) :=
    funext (deriv_comp_add_const F s)
  rw [hf] at h
  have hAt : HasDerivAt (fun t => deriv F (t+s))
      ((a*c-b^2)*(x.1*u.2-x.2*u.1)^2/
        (Real.sqrt (transverseQuadratic a b c (x+s • u)))^3) (s-s) := by
    simpa only [sub_self] using h
  simpa only [sub_add_cancel,F] using hAt.comp_sub_const s s

/-- The reference norm averaged over a complete axial period has
uniform strictly positive curvature away from radial directions. -/
theorem averagedTransverseNorm_line_secondDerivative_lower
    (a b c : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (hElliptic : ∀ t (y : ℝ × ℝ), y ≠ 0 → 0 < transverseQuadratic (a t) (b t) (c t) y)
    {x u : ℝ × ℝ} (hx : x ≠ 0) {D M w : ℝ} (hD : 0 < D) (hw : 0 < w)
    (hDet : ∀ t ∈ Icc (0 : ℝ) 1, D ≤ a t*c t-(b t)^2)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, transverseQuadratic (a t) (b t) (c t) x ≤ M)
    (hCross : w ≤ |x.1*u.2-x.2*u.1|) :
    0 < D*w^2/(Real.sqrt M)^3 ∧
      D*w^2/(Real.sqrt M)^3 ≤ deriv (deriv (fun t : ℝ => averagedTransverseNorm a b c (x+t • u))) 0 := by
  let U := {s : ℝ | x+s • u ≠ 0}
  have hLine : Continuous (fun s : ℝ => x+s • u) := by fun_prop
  have hU : IsOpen U := isOpen_ne_fun hLine continuous_const
  have hU0 : 0 ∈ U := by simpa only [U,mem_ofPred_eq,zero_smul,add_zero] using hx
  let Q (s t : ℝ) := transverseQuadratic (a t) (b t) (c t) (x+s • u)
  let F (s t : ℝ) := Real.sqrt (Q s t)
  let N (s t : ℝ) := slopeNumerator (a t) (b t) (c t) (x+s • u) u
  let L (s t : ℝ) := N s t/F s t
  let W (t : ℝ) := (a t*c t-(b t)^2)*(x.1*u.2-x.2*u.1)^2
  let L' (s t : ℝ) := W t/(F s t)^3
  have hQ : Continuous (Function.uncurry Q) := by
    simp only [Q,transverseQuadratic]
    fun_prop
  have hF : Continuous (Function.uncurry F) := Real.continuous_sqrt.comp hQ
  have hN : Continuous (Function.uncurry N) := by
    simp only [N,slopeNumerator]
    fun_prop
  have hW : Continuous (fun p : ℝ × ℝ => W p.2) := by
    simp only [W]
    fun_prop
  have hPos (s : ℝ) (hs : s ∈ U) (t : ℝ) : 0 < F s t :=
    Real.sqrt_pos.mpr (hElliptic t _ hs)
  have hL : ContinuousOn (Function.uncurry L) (U ×ˢ (univ : Set ℝ)) :=
    hN.continuousOn.div hF.continuousOn (fun p hp => (hPos p.1 hp.1 p.2).ne')
  have hL' : ContinuousOn (Function.uncurry L') (U ×ˢ (univ : Set ℝ)) :=
    hW.continuousOn.div (hF.pow 3).continuousOn
      (fun p hp => pow_ne_zero _ (hPos p.1 hp.1 p.2).ne')
  have hD₁ (s : ℝ) (hs : s ∈ U) (t : ℝ) : HasDerivAt (fun z => F z t) (L s t) s :=
    hasDerivAt_transverseNorm_line_aux (a t) (b t) (c t) x u s (hElliptic t _ hs)
  have hD₂ (s : ℝ) (hs : s ∈ U) (t : ℝ) : HasDerivAt (fun z => L z t) (L' s t) s := by
    have he := hasDerivAt_deriv_transverseNorm_line_at (a t) (b t) (c t) x u s (hElliptic t _ hs)
    refine he.congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hs] with z hz
    exact (hD₁ z hz t).deriv.symm
  have hAvg := hasDerivAt_deriv_real_parametricUnitIntegral hU hF.continuousOn hL hL' hD₁ hD₂ hU0
  have hPosM : 0 < M := (hElliptic 0 x hx).trans_le (hM 0 ⟨le_rfl,zero_le_one⟩)
  refine ⟨by positivity,?_⟩
  change D*w^2/(Real.sqrt M)^3 ≤ deriv (deriv (fun s => ∫ t in (0 : ℝ)..1, F s t)) 0
  rw [hAvg.deriv]
  have hL'0 : Continuous (L' 0) := by
    have hc₀ : Continuous (fun t : ℝ => ((0 : ℝ),t)) := continuous_const.prodMk continuous_id
    have hm : MapsTo (fun t : ℝ => ((0 : ℝ),t)) univ (U ×ˢ (univ : Set ℝ)) :=
      fun t _ => ⟨hU0,mem_univ t⟩
    exact hL'.comp_continuous hc₀ (fun t => hm (mem_univ t))
  have hBound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : D*w^2/(Real.sqrt M)^3 ≤ L' 0 t := by
    have hKnown := (transverseNorm_line_secondDerivative_lower (a t) (b t) (c t) x u
      (hElliptic t x hx) hD (hDet t ht) (hM t ht) hw hCross).2
    rw [(hasDerivAt_deriv_transverseNorm_line (a t) (b t) (c t) x u (hElliptic t x hx)).deriv] at hKnown
    simpa only [L',W,F,Q,zero_smul,add_zero] using hKnown
  have hMono := intervalIntegral.integral_mono_on (μ := volume) (zero_le_one : (0 : ℝ) ≤ 1)
    intervalIntegrable_const (hL'0.intervalIntegrable 0 1) hBound
  simpa only [intervalIntegral.integral_const,sub_zero,one_smul] using hMono

end PeriodicAcoustic.Class20
