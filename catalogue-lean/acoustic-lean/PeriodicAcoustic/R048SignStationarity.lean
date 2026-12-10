import PeriodicAcoustic.R048Modulation
import PeriodicAcoustic.Class49TransverseSignLocalization
import PeriodicAcoustic.Class38BridgeSliceEntries
import PeriodicAcoustic.Class39OpticalFamilyCriterion

/-! A positive signed imaginary pairing forces the tangential block to be axially stationary. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix

namespace PeriodicAcoustic.PassiveJet

open Class37 Class38 Class39 Class43 Class49

attribute [local instance] circleHaarMeasureSpace
local instance passiveJetCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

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
private theorem trialRow_profile_pair (alpha : Cell → ℝ) (rawSign_alpha_continuous : Continuous alpha) (Q : Finset TransverseIndex)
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

def directionalProfile (A : Field) (q : Index) (x : Cell) : ℝ :=
  ∑ i, ∑ j, modeMomentum q i * modeMomentum q j * A x i j

private theorem directionalProfile_continuous (A : Field) (q : Index)
    (hA : ∀ i j, Continuous (fun x => A x i j)) : Continuous (directionalProfile A q) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (hA i j).const_mul _

private theorem directional_profile_pair (A : Field) (hA : BoundedField A) (q : Index)
    (hα : Continuous (directionalProfile A q)) (v u : CellL2) :
    inner ℂ v (axialProfileMultiplier (directionalProfile A q) hα u) =
      ∑ i, ∑ j, ((modeMomentum q i * modeMomentum q j : ℝ) : ℂ) * inner ℂ v (fieldEntryCLM A hA i j u) := by
  let T (i j : Fin 3) := fieldEntryCLM A hA i j u
  let w (i j : Fin 3) := ((modeMomentum q i * modeMomentum q j : ℝ) : ℂ)
  let M := axialProfileMultiplier (directionalProfile A q) hα
  have hM : M u = ∑ i, ∑ j, w i j • T i j := by
    apply Lp.ext
    have hT : ∀ᵐ x ∂(volume : Measure Cell), ∀ i j,
        (w i j • T i j : CellL2) x = w i j * ((A x i j : ℂ) * u x) :=
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => by
        filter_upwards [Lp.coeFn_smul (w i j) (T i j), fieldEntryCLM_ae A hA i j u] with x hx hy
        simp only [hx, Pi.smul_apply, smul_eq_mul, T, hy]
    have hs : ∀ᵐ x ∂(volume : Measure Cell), ∀ i,
        (∑ j, w i j • T i j : CellL2) x = ∑ j, (w i j • T i j : CellL2) x :=
      ae_all_iff.mpr fun i => Lp.coeFn_fun_finsetSum Finset.univ (fun j => w i j • T i j)
    filter_upwards [hT, hs, Lp.coeFn_fun_finsetSum Finset.univ (fun i => ∑ j, w i j • T i j),
      fieldEntryCLM_ae (fun x _ _ => directionalProfile A q x) (continuous_boundedField (fun _ _ => hα)) 0 0 u]
      with x hTx hsx hsum hMux
    change (M u) x = (directionalProfile A q x : ℂ) * u x at hMux
    rw [hMux, hsum]
    simp only [hsx, hTx]
    simp only [directionalProfile, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, w, mul_assoc]
  rw [hM]
  simp only [inner_sum, inner_smul_right, T, w]

private theorem two_rows_im (M : CellL2 →L[ℂ] CellL2) (hM : M.IsSymmetric)
    (f g : CellL2) (p : ℂ) :
    (inner ℂ (f - p • g) (M (f + p • g))).im = 2 * (p * inner ℂ f (M g)).im := by
  have hc (a b : CellL2) : inner ℂ b (M a) = conj (inner ℂ a (M b)) := by
    rw [inner_conj_symm]
    exact (hM b a).symm
  have hd (a : CellL2) : (inner ℂ a (M a)).im = 0 := by
    have h := congrArg Complex.im (hc a a)
    simp only [Complex.conj_im] at h
    linarith
  simp only [map_add, map_smul, inner_sub_left, inner_add_right, inner_smul_left, inner_smul_right]
  rw [hc f g]
  simp only [Complex.sub_im, Complex.sub_re, Complex.add_im, Complex.mul_im, Complex.mul_re,
    Complex.conj_im, Complex.conj_re, hd, mul_zero, zero_add]
  ring

private theorem profile_positive_Fourier_zero
    (α : Cell → ℝ) (hα : Continuous α)
    (hPos : ∀ (Q : Finset TransverseIndex) (c : TransverseIndex → ℂ) (r : Fin 2 → ℤ) (a : Fin 2 → ℂ),
      let u := rawSignTrialGraph Q c r a
      0 ≤ (inner ℂ (formGraphValue 0 (rawSignGraph Real.pi u))
        (axialProfileMultiplier α hα (formGraphValue 0 u))).im)
    (y : TransverseCell) (ell : ℤ) (hEll : 0 < ell) : axialSliceFourierCoeff α y ell = 0 := by
  by_contra hne
  let p := -Complex.I * conj (axialSliceFourierCoeff α y ell)
  let W (x : TransverseCell) := (p * axialSliceFourierCoeff α x ell).im
  have hW : Continuous W := Complex.continuous_im.comp ((axialSliceFourierCoeff_continuous α hα ell).const_mul p)
  have hNeg : W y < 0 := by
    have hp : 0 < Complex.normSq (axialSliceFourierCoeff α y ell) := Complex.normSq_pos.mpr hne
    dsimp only [W, p]
    simp only [mul_assoc, ← Complex.normSq_eq_conj_mul_self, Complex.mul_im,
      Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, zero_add, neg_mul, one_mul]
    exact neg_neg_of_pos hp
  obtain ⟨Q, c, hQ⟩ := exists_transverseFourier_sum_integral_neg_of_at W hW hNeg
  change (∫ x, W x * ‖rawSignTransversePolynomial Q c x‖^2) < 0 at hQ
  let r : Fin 2 → ℤ := ![0, -ell]
  let a : Fin 2 → ℂ := ![1, p]
  let f := formGraphValue 0 (rawSignTrialRow Q c 0)
  let g := formGraphValue 0 (rawSignTrialRow Q c (-ell))
  let M := axialProfileMultiplier α hα
  have hPlus : rawSignRowSign Real.pi 0 = 1 := by
    simp [rawSignRowSign, rawSignMomentum, Real.pi_pos.le]
  have hMinus : rawSignRowSign Real.pi (-ell) = -1 := by
    unfold rawSignRowSign rawSignMomentum
    have h : (1 : ℝ) ≤ ell := by exact_mod_cast (show 1 ≤ ell by omega)
    have hp := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * Real.pi by positivity)
    push_cast
    rw [ite_eq_right]
    linarith only [hp, Real.pi_pos]
  have h := hPos Q c r a
  dsimp only at h
  rw [rawSignGraph_trial] at h
  simp only [rawSignTrialGraph, Fin.sum_univ_two, r, a,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hPlus, hMinus,
    Complex.ofReal_one, Complex.ofReal_neg, one_smul, neg_smul] at h
  have hTrial : 0 ≤ (inner ℂ (f - p • g) (M (f + p • g))).im := by
    simpa only [f, g, M, ← sub_eq_add_neg, map_add, map_sub, map_smul] using h
  have hM := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (axialProfileMultiplier_isSelfAdjoint α hα)
  rw [two_rows_im M hM] at hTrial
  have hp : (p * inner ℂ f (M g)).im = ∫ x, W x * ‖rawSignTransversePolynomial Q c x‖^2 := by
    change (p * inner ℂ (formGraphValue 0 (rawSignTrialRow Q c 0))
      (M (formGraphValue 0 (rawSignTrialRow Q c (-ell))))).im = _
    rw [trialRow_profile_pair α hα, sub_neg_eq_add, zero_add, ← integral_const_mul]
    have hC : Continuous fun x : TransverseCell => p * (axialSliceFourierCoeff α x ell *
        (‖rawSignTransversePolynomial Q c x‖^2 : ℝ)) := by
      apply Continuous.const_mul
      apply (axialSliceFourierCoeff_continuous α hα ell).mul
      apply Complex.continuous_ofReal.comp
      exact ((continuous_finsetSum _ fun i _ => (mFourier i).continuous.const_mul (c i)).norm.pow 2)
    have hInt : Integrable (fun x : TransverseCell => p * (axialSliceFourierCoeff α x ell *
        (‖rawSignTransversePolynomial Q c x‖^2 : ℝ))) (volume : Measure TransverseCell) :=
      hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hIm := (integral_im hInt).symm
    change (∫ x : TransverseCell, p * (axialSliceFourierCoeff α x ell *
      (‖rawSignTransversePolynomial Q c x‖^2 : ℝ))).im = _ at hIm
    rw [hIm]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change (p * (axialSliceFourierCoeff α x ell * (‖rawSignTransversePolynomial Q c x‖^2 : ℝ))).im = _
      rw [← mul_assoc]
      simp only [W, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
  linarith only [hTrial, hp, hQ]

private theorem circle_constant_of_fourier_zero {f : C(UnitAddCircle, ℂ)}
    (h : ∀ j : ℤ, j ≠ 0 → fourierCoeff f j = 0) : ∀ x, f x = fourierCoeff f 0 := by
  classical
  have hc : fourierCoeff f = fun j => if j = 0 then fourierCoeff f 0 else 0 := by
    funext j
    by_cases hj : j = 0
    · subst j
      simp
    · simp only [hj, ite_false, h j hj]
  have hs : Summable (fourierCoeff f) := by
    rw [hc]
    exact (hasSum_ite_eq _ _).summable
  intro x
  have he := has_pointwise_sum_fourier_series_of_summable hs x
  rw [hc] at he
  have he' : (fun i : ℤ => ((if i = 0 then fourierCoeff f 0 else 0) • fourier i x : ℂ)) =
      fun i => if i = 0 then fourierCoeff f 0 else 0 := by
    funext i
    by_cases hi : i = 0
    · subst i
      simp
    · simp only [hi, ite_false, zero_smul]
  rw [he'] at he
  exact he.unique (hasSum_ite_eq _ _)

theorem directionalProfile_stationary_of_signed_pairing
    (A : Field) (hA : BoundedField A) (hContinuous : ∀ i j, Continuous (fun x => A x i j))
    (E : ℝ) (z : Fin 3 → ℂ)
    (hPos : ∀ (Q : Finset TransverseIndex) (c : TransverseIndex → ℂ) (r : Fin 2 → ℤ) (a : Fin 2 → ℂ)
      (m : Index), m 0 = 0 →
      let u := characterGraphMul 0 m (rawSignTrialGraph Q c r a)
      0 ≤ (inner ℂ (rawSignGraph Real.pi u) (complexFormPencil A hA E z u)).im)
    (q : Index) (hq : q 0 = 0) (y : TransverseCell) (t t' : UnitAddCircle) :
    directionalProfile A q (axialCirclePoint t y) = directionalProfile A q (axialCirclePoint t' y) := by
  let α := directionalProfile A q
  have hα := directionalProfile_continuous A q hContinuous
  have hLead (Q : Finset TransverseIndex) (c : TransverseIndex → ℂ) (r : Fin 2 → ℤ) (a : Fin 2 → ℂ) :=
    signed_principal_nonneg_of_character_trials A hA E Real.pi z q hq (rawSignTrialGraph Q c r a)
      (hPos Q c r a)
  have hn (j : ℤ) (hj : j ≠ 0) : axialSliceFourierCoeff α y j = 0 := by
    have hpos (ell : ℤ) (hEll : 0 < ell) : axialSliceFourierCoeff α y ell = 0 := by
      apply profile_positive_Fourier_zero α hα _ y ell hEll
      intro Q c r a
      dsimp only [α]
      rw [directional_profile_pair A hA q hα]
      exact hLead Q c r a
    by_cases h : 0 < j
    · exact hpos j h
    · have hNeg := hpos (-j) (by omega)
      rw [axialSliceFourierCoeff_neg] at hNeg
      simpa only [map_zero, Complex.conj_conj] using congrArg conj hNeg
  let f : C(UnitAddCircle, ℂ) := ⟨fun t => (α (axialCirclePoint t y) : ℂ), by
    apply Complex.continuous_ofReal.comp (hα.comp _)
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_id
    · exact continuous_const⟩
  have hf := circle_constant_of_fourier_zero (f := f) hn
  exact Complex.ofReal_injective ((hf t).trans (hf t').symm)

/-- Nonnegativity of the physical sign-paired imaginary form on smooth
trigonometric trials forces every tangential entry to be axially stationary. -/
theorem tangential_stationary_of_signed_imaginary_pairing
    (A : Field) (hA : BoundedField A) (hContinuous : ∀ i j, Continuous (fun x => A x i j))
    (hSym : ∀ x i j, A x i j = A x j i) (E : ℝ) (z : Fin 3 → ℂ)
    (hPos : ∀ (Q : Finset TransverseIndex) (c : TransverseIndex → ℂ) (r : Fin 2 → ℤ) (a : Fin 2 → ℂ)
      (m : Index), m 0 = 0 →
      let u := characterGraphMul 0 m (rawSignTrialGraph Q c r a)
      0 ≤ (inner ℂ (rawSignGraph Real.pi u) (complexFormPencil A hA E z u)).im)
    (y : TransverseCell) (t t' : UnitAddCircle) (i j : Fin 2) :
    A (axialCirclePoint t y) i.succ j.succ = A (axialCirclePoint t' y) i.succ j.succ := by
  have hBase (q : Index) (hq : q 0 = 0) :=
    directionalProfile_stationary_of_signed_pairing A hA hContinuous E z hPos q hq y t t'
  have h11 := hBase ![0, 1, 0] rfl
  have h22 := hBase ![0, 0, 1] rfl
  have h12 := hBase ![0, 1, 1] rfl
  simp [directionalProfile, modeMomentum, Fin.sum_univ_three] at h11 h22 h12
  have hK : (2 * Real.pi) * (2 * Real.pi) ≠ 0 := by positivity
  have hr : A (axialCirclePoint t y) 1 2 = A (axialCirclePoint t' y) 1 2 := by
    apply mul_left_cancel₀ hK
    rw [hSym _ 2 1, hSym _ 2 1, h11, h22] at h12
    linarith only [h12]
  fin_cases i <;> fin_cases j
  · exact h11
  · exact hr
  · exact (hSym _ 2 1).trans (hr.trans (hSym _ 1 2))
  · exact h22

end PeriodicAcoustic.PassiveJet

