import PeriodicAcoustic.Class39OpticalFamily
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiate a transverse Fourier coefficient in the ordinary
axial variable. This identifies the uniform two-mode input with the
source's usual (C^1) convergence. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped Topology

namespace PeriodicAcoustic.Class39

open Class37 Class43
attribute [local instance] circleHaarMeasureSpace
local instance opticalC1CircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem axialCirclePoint_C1_add_real (s t : ℝ) (y : TransverseCell) :
    axialCirclePoint ((s+t : ℝ) : UnitAddCircle) y =
      axialCirclePoint (s : UnitAddCircle) y+coordinateShift 0 t := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [axialCirclePoint,coordinateShift]

private theorem opticalSlice_real_hasDerivAt {u : Cell → ℝ}
    (hu : SmoothPeriodicScalar (fun x => (u x : ℂ))) (t : ℝ) (y : TransverseCell) :
    HasDerivAt (fun s : ℝ => u (axialCirclePoint (s : UnitAddCircle) y))
      (realCoordinateDeriv 0 u (axialCirclePoint (t : UnitAddCircle) y)) t := by
  have h := hu.hasDerivAt_translate (axialCirclePoint (t : UnitAddCircle) y) 0 0
  rw [coordinateShift_zero,add_zero,coordinateDeriv_ofReal u hu 0] at h
  have hh := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h
  have ht : HasDerivAt (fun s : ℝ => u (axialCirclePoint ((t+s : ℝ) : UnitAddCircle) y))
      (realCoordinateDeriv 0 u (axialCirclePoint (t : UnitAddCircle) y)) (t-t) := by
    simpa only [Function.comp_def,Complex.reCLM_apply,Complex.ofReal_re,sub_self,axialCirclePoint_C1_add_real] using hh
  have he (s : ℝ) : t+(s-t) = s := by ring
  simpa only [he] using ht.comp_sub_const t t

private theorem continuous_opticalC1_slice (s : UnitAddCircle) :
    Continuous (fun y : TransverseCell => axialCirclePoint s y) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_const
  · exact continuous_apply j

/-- Taking a first axial derivative commutes with the actual transverse
Fourier integral. -/
theorem opticalTransverseSliceCoeff_hasDerivAt
    (u : Cell → ℝ) (hu : SmoothPeriodicScalar (fun x => (u x : ℂ))) (q : TransverseIndex) (s : ℝ) :
    HasDerivAt (fun t : ℝ => opticalTransverseSliceCoeff u (t : UnitAddCircle) q)
      (opticalTransverseSliceCoeff (realCoordinateDeriv 0 u) (s : UnitAddCircle) q) s := by
  let F (t : ℝ) (y : TransverseCell) := mFourier (-q) y*(u (axialCirclePoint (t : UnitAddCircle) y) : ℂ)
  let F' (t : ℝ) (y : TransverseCell) :=
    mFourier (-q) y*(realCoordinateDeriv 0 u (axialCirclePoint (t : UnitAddCircle) y) : ℂ)
  have hD : SmoothPeriodicScalar (fun x => (realCoordinateDeriv 0 u x : ℂ)) :=
    coordinateDeriv_ofReal u hu 0 ▸ hu.coordinateDerivative 0
  have hF (t : ℝ) : Continuous (F t) :=
    (mFourier (-q)).continuous.mul (hu.continuous.comp (continuous_opticalC1_slice _))
  have hF' (t : ℝ) : Continuous (F' t) :=
    (mFourier (-q)).continuous.mul (hD.continuous.comp (continuous_opticalC1_slice _))
  obtain ⟨B,_,hB⟩ := exists_axialDerivativesBounded_of_smooth hu 1
  have hBound : ∀ᵐ y : TransverseCell, ∀ t ∈ (univ : Set ℝ), ‖F' t y‖ ≤ B := by
    apply Eventually.of_forall
    intro y t _
    have h := hB 1 le_rfl (axialCirclePoint (t : UnitAddCircle) y)
    change |realCoordinateDeriv 0 u (axialCirclePoint (t : UnitAddCircle) y)| ≤ B at h
    have hunit : ‖mFourier (-q) y‖ = 1 := by
      simp [mFourier,fourier_apply,Circle.norm_coe]
    simpa only [F',norm_mul,hunit,one_mul,Complex.norm_real,Real.norm_eq_abs] using h
  have hDiff : ∀ᵐ y : TransverseCell, ∀ t ∈ (univ : Set ℝ), HasDerivAt (F · y) (F' t y) t := by
    apply Eventually.of_forall
    intro y t _
    exact ((opticalSlice_real_hasDerivAt hu t y).ofReal_comp).const_mul (mFourier (-q) y)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := F) (F' := F')
    univ_mem (Eventually.of_forall fun t => (hF t).aestronglyMeasurable)
    ((hF s).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hF' s).aestronglyMeasurable hBound (integrable_const B) hDiff).2
  exact h

theorem opticalTransverseSliceCoeff_deriv
    (u : Cell → ℝ) (hu : SmoothPeriodicScalar (fun x => (u x : ℂ))) (q : TransverseIndex) (s : ℝ) :
    deriv (fun t : ℝ => opticalTransverseSliceCoeff u (t : UnitAddCircle) q) s =
      opticalTransverseSliceCoeff (realCoordinateDeriv 0 u) (s : UnitAddCircle) q :=
  (opticalTransverseSliceCoeff_hasDerivAt u hu q s).deriv

theorem tendstoUniformly_optical_circle_iff_real_lift {ι : Type*} (l : Filter ι)
    (F : ι → UnitAddCircle → ℂ) :
    TendstoUniformly F 0 l ↔ TendstoUniformly (fun i (s : ℝ) => F i (s : UnitAddCircle)) 0 l := by
  rw [Metric.tendstoUniformly_iff,Metric.tendstoUniformly_iff]
  constructor
  · intro h ε hε
    filter_upwards [h ε hε] with i hi
    exact fun s => hi (s : UnitAddCircle)
  · intro h ε hε
    filter_upwards [h ε hε] with i hi
    intro s
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective s
    exact hi t

/-- Uniform convergence of the usual derivative of each lifted transverse
mode is exactly the axial-derivative hypothesis in the family theorem. -/
theorem tendstoUniformly_opticalTransverseSlice_derivative_iff
    {ι : Type*} (l : Filter ι) (u : ι → Cell → ℝ)
    (hu : ∀ i, SmoothPeriodicScalar (fun x => (u i x : ℂ))) (q : TransverseIndex) :
    TendstoUniformly (fun i s => opticalTransverseSliceCoeff (realCoordinateDeriv 0 (u i)) s q) 0 l ↔
      TendstoUniformly (fun i (s : ℝ) =>
        deriv (fun t : ℝ => opticalTransverseSliceCoeff (u i) (t : UnitAddCircle) q) s) 0 l := by
  simp_rw [opticalTransverseSliceCoeff_deriv _ (hu _)]
  exact tendstoUniformly_optical_circle_iff_real_lift l _

end PeriodicAcoustic.Class39

