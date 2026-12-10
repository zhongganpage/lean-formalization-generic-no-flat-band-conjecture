import PeriodicAcoustic.Class71SignedHorizontalForm
import PeriodicAcoustic.Class71WeightedKernelBound
import PeriodicAcoustic.Class37AxialSliceGraph

/-! The pointwise optical commutator bound integrates to the sharp
weighted global bound in the physical (L^2) space. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class71

open Class37 Class43

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem integral_le_of_optical_slice_le {f g : Cell → ℝ}
    (hf : Integrable f) (hg : Integrable g)
    (hle : ∀ᵐ y ∂(volume : Measure TransverseCell),
      (∫ t : UnitAddCircle, f (axialCirclePoint t y)) ≤
      ∫ t : UnitAddCircle, g (axialCirclePoint t y)) :
    (∫ x, f x) ≤ ∫ x, g x := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) 0
  have he : MeasurePreserving e (volume : Measure Cell)
      ((volume : Measure UnitAddCircle).prod (volume : Measure TransverseCell)) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) 0
  have hpoint (t : UnitAddCircle) (y : TransverseCell) : e.symm (t,y) = axialCirclePoint t y := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,axialCirclePoint]
    · simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,axialCirclePoint]
  have hfp := (he.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hf
  have hgp := (he.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hg
  rw [← he.symm.integral_comp e.symm.measurableEmbedding f,
    ← he.symm.integral_comp e.symm.measurableEmbedding g,
    integral_prod_symm (fun z => f (e.symm z)) hfp,
    integral_prod_symm (fun z => g (e.symm z)) hgp]
  apply integral_mono_ae hfp.integral_prod_right hgp.integral_prod_right
  filter_upwards [hle] with y hy
  simpa only [Function.comp_apply,hpoint] using hy

private theorem integrable_norm_sq_of_cell (u : CellL2) :
    Integrable (fun x => ‖u x‖^2) (volume : Measure Cell) :=
  (L2.integrable_inner (𝕜 := ℂ) u u).re.congr
    (Eventually.of_forall fun x => (norm_sq_eq_re_inner (𝕜 := ℂ) (u x)).symm)

private theorem norm_sq_cell_eq_integral (u : CellL2) :
    ‖u‖^2 = ∫ x, ‖u x‖^2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),L2.inner_def,← integral_re (L2.integrable_inner u u)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => (norm_sq_eq_re_inner (𝕜 := ℂ) (u x)).symm

theorem opticalRows_norm_sq_eq_integral (X : OpticalHorizontalRows) :
    ‖X‖^2 = ∫ x : Cell, ∑ i, ‖X i x‖^2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),RCLike.re_eq_complex_re,PiLp.inner_apply,Complex.re_sum,
    integral_finsetSum _ (fun i _ => integrable_norm_sq_of_cell (X i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [← norm_sq_cell_eq_integral (X i),norm_sq_eq_re_inner (𝕜 := ℂ)]
  rfl

private theorem integrable_bounded_mass (b : C(Cell,ℝ)) (u : CellL2) :
    Integrable (fun x => b x*‖u x‖^2) (volume : Measure Cell) := by
  apply (L2.integrable_inner (𝕜 := ℂ) u (realProfileMul b u)).re.congr
  filter_upwards [realProfileMul_ae b u] with x h
  change (inner ℂ (u x) (realProfileMul b u x)).re = _
  rw [h]
  change (inner ℂ (u x) ((b x : ℂ) • u x)).re = _
  rw [inner_smul_right,inner_self_eq_norm_sq_to_K]
  simp [pow_two,Complex.mul_re]

/-- The fiberwise weighted commutator estimate at size
(C(y)/sqrt{w(y)}) has global bound (Ksqrt{M}), where
(K^2) bounds (C(y)^2/(w(y)overline b(y))). -/
theorem opticalRows_norm_le_of_pointwiseSlices
    (X : OpticalHorizontalRows) (u : CellL2) (bbar : C(Cell,ℝ))
    (B w C : TransverseCell → ℝ) (hLift : ∀ t y, bbar (axialCirclePoint t y) = B y)
    (hB : ∀ y, 0 < B y) (K : ℝ) (hK : 0 ≤ K)
    (hCap : ∀ y, (C y)^2/(w y * B y) ≤ K^2)
    (hSlice : ∀ᵐ y ∂(volume : Measure TransverseCell),
      (∫ t : UnitAddCircle, ∑ i, ‖X i (axialCirclePoint t y)‖^2) ≤
      ((C y)^2/(w y)) * ∫ t : UnitAddCircle, ‖u (axialCirclePoint t y)‖^2) :
    ‖X‖ ≤ K * Real.sqrt (opticalWeightedMass bbar u) := by
  have hb (x : Cell) : 0 ≤ bbar x := by
    have hx : axialCirclePoint (x 0) (transversePoint x) = x := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · rfl
    rw [← hx,hLift]
    exact (hB _).le
  have hm := opticalWeightedMass_nonneg bbar hb u
  have hSq : ‖X‖^2 ≤ K^2 * opticalWeightedMass bbar u := by
    rw [opticalRows_norm_sq_eq_integral,opticalWeightedMass,← integral_const_mul]
    apply integral_le_of_optical_slice_le
      (integrable_finsetSum _ (fun i _ => integrable_norm_sq_of_cell (X i)))
      ((integrable_bounded_mass bbar u).const_mul _)
    filter_upwards [hSlice] with y hy
    refine hy.trans ?_
    have hK' : (C y)^2 / w y ≤ K^2 * B y := by
      have h := mul_le_mul_of_nonneg_right (hCap y) (hB y).le
      rw [← div_div,div_mul_cancel₀ _ (hB y).ne'] at h
      exact h
    have hn : 0 ≤ ∫ t : UnitAddCircle, ‖u (axialCirclePoint t y)‖^2 :=
      integral_nonneg fun _ => sq_nonneg _
    simp only [hLift,integral_const_mul]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hK' hn
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK (Real.sqrt_nonneg _))).mp
  rw [mul_pow,Real.sq_sqrt hm]
  exact hSq

end PeriodicAcoustic.Class71
