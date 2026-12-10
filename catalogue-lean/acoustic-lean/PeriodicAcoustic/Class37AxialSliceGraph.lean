import PeriodicAcoustic.Class37AxialSliceFourier
import PeriodicAcoustic.Class37SmoothSameSign
import PeriodicAcoustic.PassiveSliceCoordinates

/-! Integrate a circle-slice estimate and extend it to the physical weak graph
using finite Fourier approximations of the state and its axial momentum. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace Topology

namespace PeriodicAcoustic.Class37

open Class43

attribute [local instance] circleHaarMeasureSpace
local instance axialSliceGraphCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem integral_le_of_axial_slice_le {f g : Cell → ℝ}
    (hf : Integrable f) (hg : Integrable g)
    (h : ∀ y : TransverseCell, (∫ t : UnitAddCircle, f (axialCirclePoint t y)) ≤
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
  exact Eventually.of_forall fun y => by simpa only [Function.comp_apply,hpoint] using h y

private theorem mFourier_on_axial_slice (n : Index) (t : UnitAddCircle) (y : TransverseCell) :
    mFourier n (axialCirclePoint t y) =
      fourier (n 0) t * mFourier (fun j : Fin 2 => n j.succ) y := by
  simp only [mFourier,ContinuousMap.coe_mk,Fin.prod_univ_succ,Fin.cases_zero,Fin.cases_succ,axialCirclePoint]

theorem classicalFourierPolynomial_on_axial_slice (S : Finset Index) (c : Index → ℂ)
    (t : UnitAddCircle) (y : TransverseCell) :
    classicalFourierPolynomial S c (axialCirclePoint t y) =
      ∑ n ∈ S, (c n*mFourier (fun j : Fin 2 => n j.succ) y)*fourier (n 0) t := by
  unfold classicalFourierPolynomial
  apply Finset.sum_congr rfl
  intro n _
  rw [mFourier_on_axial_slice]
  ring

private theorem norm_sq_cellL2_eq_integral (f : CellL2) :
    ‖f‖^2 = ∫ x, ‖f x‖^2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),L2.inner_def,← integral_re (L2.integrable_inner f f)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => (norm_sq_eq_re_inner (𝕜 := ℂ) (f x)).symm

private theorem axialProfileMultiplier_pair_integral (α : Cell → ℝ) (hα : Continuous α)
    (f g : CellL2) :
    (inner ℂ g (axialProfileMultiplier α hα f)).re + (inner ℂ f (axialProfileMultiplier α hα g)).re =
      ∫ x, 2*α x*(conj (f x)*g x).re := by
  let T := axialProfileMultiplier α hα
  change RCLike.re (inner ℂ g (T f)) + RCLike.re (inner ℂ f (T g)) = _
  rw [L2.inner_def,L2.inner_def,← integral_re (L2.integrable_inner g (T f)),
    ← integral_re (L2.integrable_inner f (T g)),
    ← integral_add (L2.integrable_inner g (T f)).re (L2.integrable_inner f (T g)).re]
  apply integral_congr_ae
  filter_upwards [fieldEntryCLM_ae (fun x _ _ => α x) (continuous_boundedField (fun _ _ => hα)) 0 0 f,
    fieldEntryCLM_ae (fun x _ _ => α x) (continuous_boundedField (fun _ _ => hα)) 0 0 g] with x hf hg
  change (T f) x = (α x : ℂ)*f x at hf
  change (T g) x = (α x : ℂ)*g x at hg
  rw [hf,hg]
  simp only [RCLike.inner_apply,RCLike.re_eq_complex_re,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im,zero_mul,add_zero,sub_zero]
  ring

/-- A signed circle estimate on finite polynomials gives the same lower bound
on the three-dimensional weak graph with the specified axial support. -/
theorem axialAnticommutatorValue_lower_of_slice
    (α : Cell → ℝ) (hα : Continuous α) (cst σ : ℝ) (S : Set ℤ)
    (hlocal : ∀ (J : Finset Index) (z : Index → ℂ) (y : TransverseCell),
      (∀ n ∈ J, n 0 ∈ S) →
      let f := classicalFourierPolynomial J z
      let g := classicalFourierPolynomial J (fun n => (axialLabelMomentum (n 0) : ℂ)*z n)
      cst*(∫ t : UnitAddCircle, ‖f (axialCirclePoint t y)‖^2) ≤
        ∫ t : UnitAddCircle, σ*(2*α (axialCirclePoint t y)*
          (conj (f (axialCirclePoint t y))*g (axialCirclePoint t y)).re))
    {u : formGraph 0} (hu : AxialL2SupportedOn S (formGraphValue 0 u)) :
    cst*‖formGraphValue 0 u‖^2 ≤ σ*axialAnticommutatorValue (axialProfileMultiplier α hα) u := by
  classical
  let T := axialProfileMultiplier α hα
  let v := formGraphEquiv 0 u
  have hval := tendsto_truncate_val 0 v
  have hgrad := tendsto_truncate_grad 0 v 0
  have hmultVal := (T.continuous.continuousAt (x := v.val)).tendsto.comp hval
  have hmultGrad := (T.continuous.continuousAt (x := v.grad 0)).tendsto.comp hgrad
  have hleft := (hval.norm.pow 2).const_mul cst
  have hr₁ := Complex.continuous_re.continuousAt.tendsto.comp (hgrad.inner (𝕜 := ℂ) hmultVal)
  have hr₂ := Complex.continuous_re.continuousAt.tendsto.comp (hval.inner (𝕜 := ℂ) hmultGrad)
  refine le_of_tendsto_of_tendsto' hleft ((hr₁.add hr₂).const_mul σ) ?_
  intro J
  let K := J.filter (fun n => n 0 ∈ S)
  let z := mFourierCoeff v.val
  let w (n : Index) := (axialLabelMomentum (n 0) : ℂ)*z n
  let f := classicalFourierPolynomial K z
  let g := classicalFourierPolynomial K w
  have hz (n : Index) (hn : n 0 ∉ S) : z n = 0 := hu n hn
  have hw : mFourierCoeff (v.grad 0) = w := by
    funext n
    simpa only [w,z,momentum,Pi.zero_apply,add_zero,axialLabelMomentum] using v.grad_coeff 0 n
  have hpoly_z : fourierPolynomial J z = fourierPolynomial K z := by
    simp only [fourierPolynomial,K,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hn : n 0 ∈ S <;> simp [hn,hz]
  have hpoly_w : fourierPolynomial J w = fourierPolynomial K w := by
    simp only [fourierPolynomial,K,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hn : n 0 ∈ S <;> simp [hn,w,hz]
  change cst*‖fourierPolynomial J z‖^2 ≤
    σ*((inner ℂ (fourierPolynomial J (mFourierCoeff (v.grad 0))) (T (fourierPolynomial J z))).re +
      (inner ℂ (fourierPolynomial J z) (T (fourierPolynomial J (mFourierCoeff (v.grad 0))))).re)
  rw [hw,hpoly_z,hpoly_w,norm_sq_cellL2_eq_integral,axialProfileMultiplier_pair_integral α hα,
    ← integral_const_mul,← integral_const_mul]
  have hFae := fourierPolynomial_ae_classical K z
  have hGae := fourierPolynomial_ae_classical K w
  rw [integral_congr_ae (by filter_upwards [hFae] with x hx; rw [hx] :
    (fun x : Cell => cst*‖fourierPolynomial K z x‖^2) =ᵐ[volume] fun x => cst*‖f x‖^2)]
  rw [integral_congr_ae (by filter_upwards [hFae,hGae] with x hx hy; rw [hx,hy] :
    (fun x : Cell => σ*(2*α x*(conj (fourierPolynomial K z x)*fourierPolynomial K w x).re)) =ᵐ[volume]
      fun x => σ*(2*α x*(conj (f x)*g x).re))]
  have hFc : Continuous (fun x : Cell => cst*‖f x‖^2) :=
    continuous_const.mul ((classicalFourierPolynomial_continuous K z).norm.pow 2)
  have hGc : Continuous (fun x : Cell => σ*(2*α x*(conj (f x)*g x).re)) :=
    continuous_const.mul ((continuous_const.mul hα).mul (Complex.continuous_re.comp
      ((Complex.continuous_conj.comp (classicalFourierPolynomial_continuous K z)).mul
        (classicalFourierPolynomial_continuous K w))))
  apply integral_le_of_axial_slice_le
    (hFc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hGc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  intro y
  rw [integral_const_mul]
  exact hlocal K z y (fun n hn => (Finset.mem_filter.mp hn).2)

end PeriodicAcoustic.Class37
