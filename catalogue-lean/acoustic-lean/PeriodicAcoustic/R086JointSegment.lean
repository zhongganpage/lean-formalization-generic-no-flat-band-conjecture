import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Complex differentiability of a compact segment integral with moving parameters. -/

noncomputable section

open MeasureTheory Set Filter Metric
open scoped Interval Topology

namespace PeriodicAcoustic.R086

theorem intervalDifferentiable_of_jointContinuity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ProperSpace E]
    {U : Set E} (hU : IsOpen U) (F : E × ℝ → ℂ) (D : E × ℝ → E →L[ℂ] ℂ)
    (hF : ContinuousOn F (U ×ˢ Icc 0 1)) (hD : ContinuousOn D (U ×ˢ Icc 0 1))
    (hDiff : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, HasFDerivAt (fun z => F (z,t)) (D (x,t)) x) :
    DifferentiableOn ℂ (fun x => ∫ t in (0 : ℝ)..1, F (x,t)) U := by
  intro x hx
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  have hr2 : 0 < r/2 := by positivity
  have hClosed : closedBall x (r/2) ⊆ U := by
    intro z hz
    apply hrU
    exact (mem_closedBall.mp hz).trans_lt (by linarith)
  have hBall : ball x (r/2) ⊆ U := ball_subset_closedBall.trans hClosed
  have continuousF (z : E) (hz : z ∈ U) : ContinuousOn (fun t => F (z,t)) (Icc 0 1) :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨hz,ht⟩)
  have continuousD : ContinuousOn (fun t => D (x,t)) (Icc 0 1) :=
    hD.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨hx,ht⟩)
  have hIntF (z : E) (hz : z ∈ U) : IntervalIntegrable (fun t => F (z,t)) volume 0 1 :=
    (continuousF z hz).intervalIntegrable_of_Icc zero_le_one
  have hIntD : IntervalIntegrable (fun t => D (x,t)) volume 0 1 :=
    continuousD.intervalIntegrable_of_Icc zero_le_one
  have hCompact : IsCompact (closedBall x (r/2) ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨C,hC⟩ := hCompact.bddAbove_image (hD.norm.mono (Set.prod_mono hClosed Subset.rfl))
  have hUoc : uIoc (0 : ℝ) 1 ⊆ Icc 0 1 := by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
  have h := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun z t => F (z,t)) (F' := fun z t => D (z,t)) (bound := fun _ => C)
    (ball_mem_nhds x hr2)
    (Filter.eventually_of_mem (ball_mem_nhds x hr2) (fun z hz =>
      (intervalIntegrable_iff.mp (hIntF z (hBall hz))).aestronglyMeasurable))
    (hIntF x hx) (intervalIntegrable_iff.mp hIntD).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun t ht z hz => hC ⟨(z,t),⟨ball_subset_closedBall hz,hUoc ht⟩,rfl⟩))
    intervalIntegrable_const
    (Filter.Eventually.of_forall (fun t ht z hz => hDiff z (hBall hz) t (hUoc ht)))
  exact h.differentiableAt.differentiableWithinAt

section AxialSegment

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

def axialSegmentMap (t : ℝ) : (ℂ × P) →L[ℂ] ℂ × P :=
  (t : ℂ) • (ContinuousLinearMap.fst ℂ ℂ P).prod 0 + (0 : (ℂ × P) →L[ℂ] ℂ).prod
    (ContinuousLinearMap.snd ℂ ℂ P)

theorem axialSegmentMap_apply (t : ℝ) (x : ℂ × P) :
    axialSegmentMap t x = ((t : ℂ)*x.1,x.2) := by
  simp [axialSegmentMap,smul_eq_mul]

private theorem continuous_axialSegmentMap : Continuous (axialSegmentMap : ℝ → (ℂ × P) →L[ℂ] ℂ × P) :=
  (Complex.continuous_ofReal.smul continuous_const).add continuous_const

private theorem continuous_axialSegmentEval : Continuous (fun p : (ℂ × P) × ℝ => axialSegmentMap p.2 p.1) :=
  ((continuous_axialSegmentMap (P := P)).comp continuous_snd).clm_apply continuous_fst

def axialPartial (F : ℂ × P → ℂ) (x : ℂ × P) : ℂ := fderiv ℂ F x (1,0)

def axialSlope (F : ℂ × P → ℂ) (x : ℂ × P) : ℂ :=
  ∫ t in (0 : ℝ)..1, axialPartial F (axialSegmentMap t x)

private theorem analyticOn_axialPartial {F : ℂ × P → ℂ} {U : Set (ℂ × P)}
    (hF : AnalyticOnNhd ℂ F U) : AnalyticOnNhd ℂ (axialPartial F) U := by
  intro x hx
  let eval := ContinuousLinearMap.apply ℂ ℂ ((1,0) : ℂ × P)
  exact (eval.analyticAt (fderiv ℂ F x)).comp (hF x hx).fderiv

theorem axialSlope_holomorphic [ProperSpace P]
    {F : ℂ × P → ℂ} {U : Set (ℂ × P)} (hU : IsOpen U) (hF : AnalyticOnNhd ℂ F U)
    (hSeg : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, axialSegmentMap t x ∈ U) :
    DifferentiableOn ℂ (axialSlope F) U := by
  let G := axialPartial F
  have hG := analyticOn_axialPartial hF
  let g (p : (ℂ × P) × ℝ) := G (axialSegmentMap p.2 p.1)
  let D (p : (ℂ × P) × ℝ) := (fderiv ℂ G (axialSegmentMap p.2 p.1)).comp (axialSegmentMap p.2)
  have hMaps : MapsTo (fun p : (ℂ × P) × ℝ => axialSegmentMap p.2 p.1) (U ×ˢ Icc 0 1) U :=
    fun p hp => hSeg p.1 hp.1 p.2 hp.2
  have hContG := hG.continuousOn.comp continuous_axialSegmentEval.continuousOn hMaps
  have hContD : ContinuousOn D (U ×ˢ Icc 0 1) := by
    have hcontF : ContinuousOn (fderiv ℂ G) U :=
      (fun x hx => (hG x hx).fderiv.continuousAt.continuousWithinAt)
    exact (hcontF.comp continuous_axialSegmentEval.continuousOn hMaps).clm_comp
      ((continuous_axialSegmentMap (P := P)).comp continuous_snd).continuousOn
  apply intervalDifferentiable_of_jointContinuity hU g D hContG hContD
  intro x hx t ht
  have hMap : HasFDerivAt (axialSegmentMap (P := P) t) (axialSegmentMap t) x :=
    (axialSegmentMap (P := P) t).hasFDerivAt (x := x)
  exact (hG _ (hSeg x hx t ht)).differentiableAt.hasFDerivAt.comp x hMap

variable [NormedSpace ℝ P] [IsScalarTower ℝ ℂ P]

theorem axialSlope_mul {F : ℂ × P → ℂ} {U : Set (ℂ × P)} (hF : AnalyticOnNhd ℂ F U)
    {x : ℂ × P} (hSeg : ∀ t ∈ Icc (0 : ℝ) 1, axialSegmentMap t x ∈ U) :
    x.1*axialSlope F x = F x-F (0,x.2) := by
  have hpath (t : ℝ) : HasDerivAt (fun u => axialSegmentMap u x) (x.1,0) t := by
    have h := ((hasDerivAt_id t).smul_const (x.1,(0 : P))).add_const ((0 : ℂ),x.2)
    simpa [axialSegmentMap_apply,Complex.real_smul] using h
  have hDeriv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun u => F (axialSegmentMap u x)) (x.1*axialPartial F (axialSegmentMap t x)) t := by
    have h := ((hF _ (hSeg t ht)).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (hpath t)
    have heq : ((x.1,0) : ℂ × P) = x.1 • ((1,0) : ℂ × P) := by simp
    change HasDerivAt (fun u => F (axialSegmentMap u x))
      (fderiv ℂ F (axialSegmentMap t x) (x.1,0)) t at h
    rwa [heq,map_smul,smul_eq_mul] at h
  have hCont : ContinuousOn (fun t => x.1*axialPartial F (axialSegmentMap t x)) (Icc 0 1) := by
    apply continuousOn_const.mul
    exact (analyticOn_axialPartial hF).continuousOn.comp
      ((continuous_axialSegmentMap (P := P)).clm_apply continuous_const).continuousOn hSeg
  rw [axialSlope,← intervalIntegral.integral_const_mul]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (f := fun t => F (axialSegmentMap t x))
    (fun t ht => hDeriv t (by rwa [uIcc_of_le zero_le_one] at ht))
    (hCont.intervalIntegrable_of_Icc zero_le_one)
  simpa [axialSegmentMap_apply] using h

/-- In the coordinate `η - e(I)`, the ordinary connection minus its axial
trace has a bounded jointly holomorphic quotient by the prepared diagonal. -/
theorem exists_axialTraceDivision [ProperSpace P]
    {U : Set (ℂ × P)} (hU : IsOpen U) (f M : ℂ × P → ℂ)
    (hf : AnalyticOnNhd ℂ f U) (hM : AnalyticOnNhd ℂ M U)
    (hSeg : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, axialSegmentMap t x ∈ U)
    (hRoot : ∀ x ∈ U, f (0,x.2) = 0)
    {r m B C : ℝ} (hm : 0 < m)
    (hNear : ∀ x ∈ U, ‖x.1‖ ≤ r → m ≤ ‖axialSlope f x‖ ∧ ‖axialPartial M x‖ ≤ C)
    (hFar : ∀ x ∈ U, r < ‖x.1‖ → m ≤ ‖f x‖ ∧ ‖M x-M (0,x.2)‖ ≤ B) :
    ∃ T : ℂ × P → ℂ, DifferentiableOn ℂ T U ∧
      ∀ x ∈ U, f x*T x = M x-M (0,x.2) ∧ ‖T x‖ ≤ max B C/m := by
  have hfExact (x : ℂ × P) (hx : x ∈ U) : x.1*axialSlope f x = f x := by
    rw [axialSlope_mul hf (hSeg x hx),hRoot x hx,sub_zero]
  have hNonzero (x : ℂ × P) (hx : x ∈ U) : axialSlope f x ≠ 0 := by
    rcases le_or_gt ‖x.1‖ r with h | h
    · exact norm_pos_iff.mp (hm.trans_le (hNear x hx h).1)
    · intro he
      have hf0 : f x = 0 := by rw [← hfExact x hx,he,mul_zero]
      exact (norm_pos_iff.mp (hm.trans_le (hFar x hx h).1)) hf0
  let T := fun x => axialSlope M x/axialSlope f x
  have hT : DifferentiableOn ℂ T U := by
    simpa only [T,div_eq_mul_inv] using (axialSlope_holomorphic hU hM hSeg).fun_mul
      ((axialSlope_holomorphic hU hf hSeg).fun_inv hNonzero)
  refine ⟨T,hT,fun x hx => ⟨?_,?_⟩⟩
  · calc
      f x*T x = (x.1*axialSlope f x)*(axialSlope M x/axialSlope f x) := by rw [hfExact x hx]
      _ = x.1*axialSlope M x := by field_simp [hNonzero x hx]
      _ = _ := axialSlope_mul hM (hSeg x hx)
  · rcases le_or_gt ‖x.1‖ r with h | h
    · have hNum : ‖axialSlope M x‖ ≤ C := by
        have hi (t : ℝ) (ht : t ∈ uIoc (0 : ℝ) 1) : ‖axialPartial M (axialSegmentMap t x)‖ ≤ C := by
          rw [uIoc_of_le zero_le_one] at ht
          have ht' := Ioc_subset_Icc_self ht
          have htx : ‖(axialSegmentMap t x).1‖ ≤ r := by
            simp only [axialSegmentMap_apply,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht'.1]
            exact (mul_le_of_le_one_left (norm_nonneg x.1) ht'.2).trans h
          exact (hNear _ (hSeg x hx t ht') htx).2
        simpa [axialSlope] using intervalIntegral.norm_integral_le_of_norm_le_const hi
      change ‖axialSlope M x/axialSlope f x‖ ≤ max B C/m
      rw [norm_div]
      exact div_le_div₀ ((norm_nonneg _).trans hNum |>.trans (le_max_right B C))
        (hNum.trans (le_max_right B C)) hm (hNear x hx h).1
    · have hb := hFar x hx h
      have hf0 := norm_pos_iff.mp (hm.trans_le hb.1)
      have hquot : T x = (M x-M (0,x.2))/f x := by
        apply (eq_div_iff hf0).mpr
        change (axialSlope M x/axialSlope f x)*f x = _
        rw [← hfExact x hx,← axialSlope_mul hM (hSeg x hx)]
        field_simp [hNonzero x hx]
      rw [hquot,norm_div]
      exact div_le_div₀ ((norm_nonneg _).trans hb.2 |>.trans (le_max_left B C))
        (hb.2.trans (le_max_left B C)) hm hb.1

end AxialSegment

end PeriodicAcoustic.R086
