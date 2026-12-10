import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A radial integral gives a primitive of a closed coframe component on a
convex chart. The derivative statement is local in the chart. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace PeriodicAcoustic.Remark068

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

def radialOneFormPrimitive (θ : E → E →L[ℝ] ℝ) (a x : E) : ℝ :=
  ∫ t in (0:ℝ)..1, θ (a+t • (x-a)) (x-a)

/-- On a convex coordinate neighborhood the radial primitive differentiates
to the original one-form when its coefficient derivative is symmetric. -/
theorem radialOneFormPrimitive_hasFDerivAt (θ : E → E →L[ℝ] ℝ)
    (hθ : ContDiff ℝ 1 θ) {s : Set E} (hs : Convex ℝ s)
    (hClosed : ∀ y ∈ s, ∀ u v, (fderiv ℝ θ y u) v = (fderiv ℝ θ y v) u)
    {a x : E} (ha : a ∈ s) (hx : x ∈ s) :
    HasFDerivAt (radialOneFormPrimitive θ a) (θ x) x := by
  let F (p : E × ℝ) := θ (a+p.2 • (p.1-a)) (p.1-a)
  have hF : ContDiff ℝ 1 F := by
    dsimp only [F]
    fun_prop
  let ι := ContinuousLinearMap.inl ℝ E ℝ
  let L (y : E) (t : ℝ) := (fderiv ℝ F (y,t)).comp ι
  have hL : Continuous (fun p : E × ℝ => L p.1 p.2) :=
    (hF.continuous_fderiv one_ne_zero).clm_comp continuous_const
  have hFcont (y : E) : Continuous (fun t : ℝ => F (y,t)) :=
    hF.continuous.comp (continuous_const.prodMk continuous_id)
  have hLcont (y : E) : Continuous (L y) :=
    hL.comp (continuous_const.prodMk continuous_id)
  have hSlice (y : E) (t : ℝ) : HasFDerivAt (fun z => F (z,t)) (L y t) y := by
    have hPair : HasFDerivAt (fun z : E => (z,t)) ι y := by
      exact (hasFDerivAt_id y).prodMk (hasFDerivAt_const t y)
    exact (hF.differentiable one_ne_zero (y,t)).hasFDerivAt.comp y hPair
  obtain ⟨M,hM⟩ := ((isCompact_closedBall x 1).prod
    (isCompact_Icc (α := ℝ) (a := 0) (b := 1))).exists_bound_of_continuousOn hL.continuousOn
  have hDiff : HasFDerivAt (radialOneFormPrimitive θ a) (∫ t in (0:ℝ)..1, L x t) x := by
    apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (s := Metric.closedBall x 1) (bound := fun _ => M) (Metric.closedBall_mem_nhds x zero_lt_one)
    · exact Eventually.of_forall fun y => (hFcont y).aestronglyMeasurable
    · exact (hFcont x).intervalIntegrable 0 1
    · exact (hLcont x).aestronglyMeasurable
    · refine Eventually.of_forall fun t ht y hy => hM (y,t) ⟨hy,?_⟩
      rw [uIoc_of_le zero_le_one] at ht
      exact ⟨ht.1.le,ht.2⟩
    · exact continuous_const.intervalIntegrable 0 1
    · exact Eventually.of_forall fun t _ y _ => hSlice y t
  suffices he : (∫ t in (0:ℝ)..1, L x t) = θ x by
    rwa [he] at hDiff
  ext v
  rw [ContinuousLinearMap.intervalIntegral_apply ((hLcont x).intervalIntegrable 0 1)]
  let γ (t : ℝ) := a+t • (x-a)
  let W (t : ℝ) := θ (γ t) v
  have hPath (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : γ t ∈ s := by
    have h := hs ha hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel (1:ℝ) t)
    convert h using 1
    simp only [γ,smul_sub,sub_smul,one_smul]
    abel
  have hValue (t : ℝ) :
      L x t v = W t + t * ((fderiv ℝ θ (γ t) v) (x-a)) := by
    have hArg : HasFDerivAt (fun y : E => a+t • (y-a))
        (t • ContinuousLinearMap.id ℝ E) x := by
      exact (((hasFDerivAt_id x).sub_const a).const_smul t).const_add a
    have hMap := (hθ.differentiable one_ne_zero (γ t)).hasFDerivAt.comp x hArg
    have hPair := hMap.clm_apply ((hasFDerivAt_id x).sub_const a)
    have he := (hSlice x t).unique hPair
    have hEval := congrArg (fun D : E →L[ℝ] ℝ => D v) he
    simpa only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
      smul_apply,ContinuousLinearMap.id_apply,map_smul,smul_eq_mul,Function.comp_apply,id_eq,W,γ] using hEval
  have hT (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) : HasDerivAt (fun b => b * W b) (L x t v) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have hArg : HasDerivAt γ (x-a) t := by
      have h := ((hasDerivAt_id t).smul_const (x-a)).const_add a
      change HasDerivAt γ (1 • (x-a)) t at h
      rwa [one_smul] at h
    have hθt := (hθ.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t hArg
    have hW : HasDerivAt W ((fderiv ℝ θ (γ t) (x-a)) v) t := by
      have h := hθt.clm_apply (hasDerivAt_const t v)
      change HasDerivAt W (((fderiv ℝ θ (γ t) (x-a)) v) + θ (γ t) 0) t at h
      rwa [map_zero,add_zero] at h
    have hProd := (hasDerivAt_id t).mul hW
    rw [hValue t, hClosed (γ t) (hPath t ht)]
    change HasDerivAt (fun b => b * W b) (1 * W t + t * ((fderiv ℝ θ (γ t) (x-a)) v)) t at hProd
    rwa [one_mul] at hProd
  have hIntegrand : Continuous (fun t : ℝ => L x t v) := (hLcont x).clm_apply continuous_const
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hT (hIntegrand.intervalIntegrable 0 1)
  simpa [W,γ] using hFTC

end PeriodicAcoustic.Remark068
