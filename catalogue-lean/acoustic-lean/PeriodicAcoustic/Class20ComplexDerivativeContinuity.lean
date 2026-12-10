import PeriodicAcoustic.Class20RiccatiInverse
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Topology.UniformSpace.HeineCantor

/-! The parameter inverse acts on jointly complex differentiable
inputs. The derivative continuity needed for integration follows from
a compact-ball Schwarz estimate on differences of translates. -/

open Filter Metric Set
open scoped Topology

namespace PeriodicAcoustic.Class20

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [ProperSpace H]

/-- Complex Fréchet derivatives are continuous on an open set in a
proper complex normed space. -/
theorem continuousOn_fderiv_of_differentiableOn_complex {U : Set H} {F : H → ℂ}
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) :
    ContinuousOn (fderiv ℂ F) U := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  obtain ⟨R,hR,hRU⟩ := Metric.isOpen_iff.mp hU x hx
  let r := R/4
  have hr : 0 < r := by dsimp [r]; positivity
  let S := closedBall x (2*r)
  have hSU : S ⊆ U := by
    intro y hy
    apply hRU
    change dist y x ≤ 2*r at hy
    rw [mem_ball]
    dsimp [r] at hy
    linarith
  have hBc : ball x r ⊆ S := by
    intro y hy
    change dist y x ≤ 2*r
    have := mem_ball.mp hy
    linarith
  have hUC := (isCompact_closedBall x (2*r)).uniformContinuousOn_of_continuous
    (hF.continuousOn.mono hSU)
  refine Metric.continuousAt_iff.mpr fun ε hε => ?_
  let τ := ε*r/4
  have hτ : 0 < τ := by dsimp [τ]; positivity
  obtain ⟨δ,hδ,hCont⟩ := Metric.uniformContinuousOn_iff.mp hUC τ hτ
  refine ⟨min r δ,lt_min hr hδ,fun y hy => ?_⟩
  let w := y-x
  have hwr : ‖w‖ < r := by simpa only [dist_eq_norm,w] using (lt_min_iff.mp hy).1
  have hwδ : ‖w‖ < δ := by simpa only [dist_eq_norm,w] using (lt_min_iff.mp hy).2
  have hxw : x+w = y := by dsimp [w]; abel
  have hShiftDist (z : H) : dist (z+w) z = ‖w‖ := by simp [dist_eq_norm]
  have hShiftS {z : H} (hz : z ∈ ball x r) : z+w ∈ S := by
    change dist (z+w) x ≤ 2*r
    have := mem_ball.mp hz
    have ht := dist_triangle (z+w) z x
    rw [hShiftDist] at ht
    linarith
  let g (z : H) := F (z+w)-F z
  have hG : DifferentiableOn ℂ g (ball x r) :=
    (hF.comp (differentiableOn_id.add_const w) (fun _ hz => hSU (hShiftS hz))).sub
      (hF.mono (hBc.trans hSU))
  have hSmall (z : H) (hz : z ∈ ball x r) : ‖g z‖ < τ := by
    have hD : dist (z+w) z < δ := (hShiftDist z).symm ▸ hwδ
    simpa only [g,dist_eq_norm] using hCont (z+w) (hShiftS hz) z (hBc hz) hD
  have hMap : MapsTo g (ball x r) (closedBall (g x) (2*τ)) := by
    intro z hz
    rw [mem_closedBall]
    calc
      dist (g z) (g x) ≤ dist (g z) 0 + dist 0 (g x) := dist_triangle _ _ _
      _ ≤ 2*τ := by
        simp only [dist_eq_norm, sub_zero, zero_sub, norm_neg]
        linarith only [hSmall z hz,hSmall x (mem_ball_self hr)]
  have hBound := Complex.norm_fderiv_le_div_of_mapsTo_ball hG hMap hr
  have hD (z : H) (hz : z ∈ U) : HasFDerivAt F (fderiv ℂ F z) z :=
    ((hF z hz).differentiableAt (hU.mem_nhds hz)).hasFDerivAt
  have hShiftDiff : HasFDerivAt (fun z => F (z+w)) (fderiv ℂ F y) x := by
    simpa only [hxw,ContinuousLinearMap.comp_id,Function.comp_def,id_eq] using
      (hD (x+w) (hSU (hShiftS (mem_ball_self hr)))).comp x ((hasFDerivAt_id x).add_const w)
  have hG' : fderiv ℂ g x = fderiv ℂ F y - fderiv ℂ F x :=
    (hShiftDiff.sub (hD x hx)).fderiv
  rw [dist_eq_norm,← hG']
  have hE : 2*τ/r = ε/2 := by dsimp [τ]; field_simp [hr.ne']; norm_num
  exact hBound.trans_lt (by rw [hE]; exact half_lt_self hε)

/-- The actual periodically normalized inverse preserves joint
complex differentiability under the common real-part margin. -/
theorem differentiableOn_linearizedRiccatiInverse_of_differentiableOn
    {U : Set H} (hU : IsOpen U) (d : H)
    (hShift : ∀ x ∈ U, ∀ t : ℝ, x+(t : ℂ) • d ∈ U)
    {v f : H → ℂ} (hv : DifferentiableOn ℂ v U) (hf : DifferentiableOn ℂ f U)
    {c h : ℝ} (hc : 0 < c) (hh : 0 < h) (hRe : ∀ x ∈ U, c ≤ (v x).re) :
    DifferentiableOn ℂ (linearizedRiccatiInverse h d v f) U := by
  let a (x : H) := ((2/h : ℝ) : ℂ) * v x
  let F (x : H) := ((1/h : ℝ) : ℂ) * f x
  change DifferentiableOn ℂ (complexPeriodicFirstOrderInverse d a F) U
  have ha : DifferentiableOn ℂ a U := hv.const_mul _
  have hF : DifferentiableOn ℂ F U := hf.const_mul _
  refine differentiableOn_complexPeriodicFirstOrderInverse_of_pos_re hU d hShift
    ha.continuousOn hF.continuousOn
    (continuousOn_fderiv_of_differentiableOn_complex hU ha)
    (continuousOn_fderiv_of_differentiableOn_complex hU hF)
    (fun x hx => ((ha x hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt)
    (fun x hx => ((hF x hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt)
    (c := 2*c/h) (by positivity) ?_
  intro x hx
  change 2*c/h ≤ (((2/h : ℝ) : ℂ) * v x).re
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  calc
    2*c/h = (2/h)*c := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hRe x hx) (div_nonneg (by norm_num) hh.le)

end PeriodicAcoustic.Class20