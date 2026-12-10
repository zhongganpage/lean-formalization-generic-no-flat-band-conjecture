import PeriodicAcoustic.Class49RawSignParityTrial
import PeriodicAcoustic.Class48SignedGraphLimit

/-! The finite axial trial with one common transverse polynomial belongs
to the physical weak graph, with the exact raw Fourier sign action. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class49

open Class37 Class38 Class39 Class43

attribute [local instance] circleHaarMeasureSpace
local instance class49RawSignCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The original literal axial coefficient is continuous. -/
theorem rawSign_alpha_continuous : Continuous alpha := by
  simpa only [field_axial] using tensor.field_continuous 0 0

def rawSignTransversePolynomial (Q : Finset TransverseIndex) (c : TransverseIndex → ℂ)
    (y : TransverseCell) : ℂ :=
  ∑ q ∈ Q, c q*mFourier q y

def rawSignTrialRow (Q : Finset TransverseIndex) (c : TransverseIndex → ℂ) (r : ℤ) :
    formGraph 0 :=
  ∑ q ∈ Q, c q • phaseGraphMode 0 (Fin.cases r q)

def rawSignTrialGraph {ι : Type*} [Fintype ι] (Q : Finset TransverseIndex)
    (c : TransverseIndex → ℂ) (r : ι → ℤ) (a : ι → ℂ) : formGraph 0 :=
  ∑ i, a i • rawSignTrialRow Q c (r i)

/-- The raw sign at the real axial phase s, applied to the whole weak
Fourier graph. -/
def rawSignGraph (s : ℝ) (u : formGraph 0) : formGraph 0 :=
  fourierSignGraph 0 (fun n => decide (rawSignMomentum s (n 0) < 0)) u

private theorem rawSign_graph_eq_of_coeff {v u : formGraph 0}
    (h : ∀ n, mFourierCoeff (formGraphValue 0 v) n = mFourierCoeff (formGraphValue 0 u) n) :
    v = u := by
  apply sub_eq_zero.mp
  apply formGraph_zero_of_value_zero 0
  rw [map_sub,sub_eq_zero]
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simpa only [mFourierBasis_repr] using h n

private theorem rawSign_mFourierBasis_coeff (m n : Index) :
    mFourierCoeff (mFourierBasis n) m = if m = n then 1 else 0 := by
  rw [← mFourierBasis_repr,HilbertBasis.repr_self,lp.single_apply,Pi.single_apply]

theorem rawSignTrialRow_supported (Q : Finset TransverseIndex) (c : TransverseIndex → ℂ) (r : ℤ) :
    AxialL2SupportedOn ({r} : Set ℤ) (formGraphValue 0 (rawSignTrialRow Q c r)) := by
  intro n hn
  have hne (q : TransverseIndex) : n ≠ Fin.cases r q := fun h => hn (congrFun h 0)
  simp only [rawSignTrialRow,map_sum,map_smul,phaseGraphMode_value]
  rw [← coefficientCLM_apply]
  simp only [map_sum,map_smul,coefficientCLM_apply,rawSign_mFourierBasis_coeff,hne,ite_false,smul_zero,
    Finset.sum_const_zero]

theorem rawSignTrialRow_projection (Q : Finset TransverseIndex)
    (c : TransverseIndex → ℂ) (r : ℤ) : axialProjection r (rawSignTrialRow Q c r) = rawSignTrialRow Q c r := by
  apply rawSign_graph_eq_of_coeff
  intro n
  rw [axialProjection_value_coeff]
  by_cases h : n 0 = r
  · exact ite_eq_left h
  · rw [ite_eq_right h,rawSignTrialRow_supported Q c r n h]

theorem rawSignGraph_coeff (s : ℝ) (u : formGraph 0) (n : Index) :
    mFourierCoeff (formGraphValue 0 (rawSignGraph s u)) n =
      (rawSignRowSign s (n 0) : ℂ)*mFourierCoeff (formGraphValue 0 u) n := by
  unfold rawSignGraph rawSignRowSign
  rw [fourierSignGraph_value_coeff]
  by_cases h : 0 ≤ rawSignMomentum s (n 0)
  · simp only [h,not_lt_of_ge h,decide_false,Bool.false_eq_true,ite_false,ite_true,Complex.ofReal_one,one_mul]
  · simp only [h,lt_of_not_ge h,decide_true,ite_true,ite_false,Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul]

theorem rawSignGraph_trial {ι : Type*} [Fintype ι]
    (Q : Finset TransverseIndex) (c : TransverseIndex → ℂ) (r : ι → ℤ) (a : ι → ℂ) (s : ℝ) :
    rawSignGraph s (rawSignTrialGraph Q c r a) =
      ∑ i, (rawSignRowSign s (r i) : ℂ) • a i • rawSignTrialRow Q c (r i) := by
  apply rawSign_graph_eq_of_coeff
  intro n
  rw [rawSignGraph_coeff]
  simp only [rawSignTrialGraph,map_sum,map_smul]
  simp_rw [← coefficientCLM_apply]
  simp only [map_sum,map_smul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hn : n 0 = r i
  · rw [hn]
    simp only [smul_eq_mul]
  · rw [coefficientCLM_apply,rawSignTrialRow_supported Q c (r i) n hn]
    simp only [smul_zero,mul_zero]

private theorem rawSignTrialRow_value_ae (Q : Finset TransverseIndex)
    (c : TransverseIndex → ℂ) (r : ℤ) :
    ∀ᵐ x ∂(volume : Measure Cell),
      formGraphValue 0 (rawSignTrialRow Q c r) x =
        fourier r (x 0)*rawSignTransversePolynomial Q c (transversePoint x) := by
  have hTerm (q : TransverseIndex) : ∀ᵐ x ∂(volume : Measure Cell),
      (c q • mFourierBasis (Fin.cases r q) : CellL2) x =
        c q*(fourier r (x 0)*mFourier q (transversePoint x)) := by
    filter_upwards [Lp.coeFn_smul (c q) (mFourierBasis (d := Fin 3) (Fin.cases r q)),
      coeFn_mFourierLp 2 (Fin.cases r q)] with x hs hm
    have hχ : mFourier (Fin.cases r q) x = fourier r (x 0)*mFourier q (transversePoint x) := by
      simp only [mFourier,ContinuousMap.coe_mk,Fin.prod_univ_succ,Fin.cases_zero,Fin.cases_succ,transversePoint]
    rw [hs]
    simpa only [Pi.smul_apply,smul_eq_mul,coe_mFourierBasis,hχ] using congrArg (c q*·) hm
  filter_upwards [Lp.coeFn_finsetSum Q (fun q => (c q • mFourierBasis (Fin.cases r q) : CellL2)),
    ae_all_iff.mpr hTerm] with x hSum hEach
  simp only [rawSignTrialRow,map_sum,map_smul,phaseGraphMode_value,hSum,Finset.sum_apply,hEach,
    rawSignTransversePolynomial,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  ring

/-- Two physical rows have precisely the Fourier slice coefficient
weighted by the squared transverse polynomial. -/
theorem rawSignTrialRow_multiplierPair (Q : Finset TransverseIndex)
    (c : TransverseIndex → ℂ) (r m : ℤ) :
    inner ℂ (formGraphValue 0 (rawSignTrialRow Q c r))
      (axialProfileMultiplier alpha rawSign_alpha_continuous (formGraphValue 0 (rawSignTrialRow Q c m))) =
      ∫ y : TransverseCell, axialSliceFourierCoeff alpha y (r-m)*
        (‖rawSignTransversePolynomial Q c y‖^2 : ℝ) := by
  let f := formGraphValue 0 (rawSignTrialRow Q c r)
  let g := formGraphValue 0 (rawSignTrialRow Q c m)
  let M := axialProfileMultiplier alpha rawSign_alpha_continuous
  let W (x : Cell) := (fourier (-(r-m)) (x 0)*(alpha x : ℂ))*
    (‖rawSignTransversePolynomial Q c (transversePoint x)‖^2 : ℝ)
  have hW : (fun x : Cell => inner ℂ (f x) ((M g) x)) =ᵐ[volume] W := by
    filter_upwards [rawSignTrialRow_value_ae Q c r,rawSignTrialRow_value_ae Q c m,
      fieldEntryCLM_ae (fun x _ _ => alpha x) (continuous_boundedField (fun _ _ => rawSign_alpha_continuous)) 0 0 g]
      with x hf hg hmul
    change f x = _ at hf
    change g x = _ at hg
    change (M g) x = (alpha x : ℂ)*g x at hmul
    rw [hmul,hf,hg]
    simp only [RCLike.inner_apply,map_mul,← fourier_neg (n := r),W]
    rw [show -(r-m) = -r+m by omega,fourier_add]
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
    ring
  change inner ℂ f (M g) = _
  rw [L2.inner_def,integral_congr_ae hW,integral_axialCirclePoint W ((L2.integrable_inner f (M g)).congr hW)]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    have hy (t : UnitAddCircle) : transversePoint (axialCirclePoint t y) = y := rfl
    simp only [W,hy,axialCirclePoint,Fin.cases_zero]
    rw [integral_mul_const]
    rfl

end PeriodicAcoustic.Class49
