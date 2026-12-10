import PeriodicAcoustic.Class39TransverseCover
import PeriodicAcoustic.Class39OpticalDerivativeBounds

/-! Two arbitrarily small transverse fundamentals remove all nontrivial
purely transverse torus periods of a repeated axial coefficient. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators Classical ComplexConjugate ContDiff

namespace PeriodicAcoustic.Class39

open Class43

attribute [local instance] circleHaarMeasureSpace
local instance : (volume : Measure UnitAddCircle).IsAddHaarMeasure :=
  inferInstanceAs AddCircle.haarAddCircle.IsAddHaarMeasure
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The two period-one transverse lattice labels, as three-dimensional indices. -/
def transverseFundamentalMode (i : Fin 2) : Index := Pi.single i.succ 1

/-- A literal two-term real trigonometric perturbation of arbitrarily
small amplitude with zero axial derivatives of every positive order. -/
def transverseFundamentalPerturbation (ε : ℝ) (x : Cell) : ℝ :=
  ε * ∑ i : Fin 2, (mFourier (transverseFundamentalMode i) x).re

private theorem mFourier_fundamental (i : Fin 2) (x : Cell) :
    mFourier (transverseFundamentalMode i) x = fourier 1 (x i.succ) :=
  mFourier_single x i.succ

private theorem mFourier_negative_fundamental (i : Fin 2) (x : Cell) :
    mFourier (-transverseFundamentalMode i) x = conj (fourier 1 (x i.succ)) := by
  rw [mFourier_neg,mFourier_fundamental]

private theorem fourier_one_eq_one_imp_zero (t : UnitAddCircle) (h : fourier 1 t = 1) : t = 0 := by
  apply AddCircle.injective_toCircle (one_ne_zero : (1:ℝ) ≠ 0)
  rw [AddCircle.toCircle_zero]
  exact Subtype.val_injective (by simpa only [fourier_one,Circle.coe_one] using h)

private theorem mFourier_neg_eq_one_of_period (f : Cell → ℂ) (v : Cell)
    (hv : ∀ x, f (x+v) = f x) (n : Index) (hn : mFourierCoeff f n ≠ 0) :
    mFourier (-n) v = 1 := by
  let F (x : Cell) := mFourier (-n) x * f x
  have hF : (fun x => F (x+v)) = fun x => mFourier (-n) v * F x := by
    funext x
    simp only [F,mFourier_eval_add,hv]
    ring
  have h := integral_add_right_eq_self (μ := volume) F v
  rw [hF,integral_const_mul] at h
  have hK : (∫ x, F x) = mFourierCoeff f n := by simp only [F,mFourierCoeff,smul_eq_mul]
  rw [hK,← one_mul (mFourierCoeff f n)] at h
  exact mul_right_cancel₀ hn (by simpa only [one_mul] using h)

private theorem repeatCoeff_fundamental_zero (α : Cell → ℝ) {j : ℕ} (hj : 2 ≤ j) (i : Fin 2) :
    mFourierCoeff (fun x => (α (transverseCoverCell j x) : ℂ)) (-transverseFundamentalMode i) = 0 := by
  let t : UnitAddCircle := (((j : ℝ)⁻¹ : ℝ) : UnitAddCircle)
  have hj' : 1 < (j:ℝ) := by exact_mod_cast (show 1 < j by omega)
  have hj₀ : (j:ℝ) ≠ 0 := by positivity
  have ht₀ : t ≠ 0 := by
    have hlo : 0 < (j:ℝ)⁻¹ := inv_pos.mpr (by linarith only [hj'])
    have hhi : (j:ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hj'
    exact fun h => hlo.ne' ((AddCircle.coe_eq_zero_iff_of_mem_Ico (show (j:ℝ)⁻¹ ∈ Ico 0 1 from
      ⟨hlo.le,hhi⟩)).mp h)
  have ht : j • t = 0 := by
    rw [show t = (((j:ℝ)⁻¹ : ℝ) : UnitAddCircle) from rfl,← AddCircle.coe_nsmul,
      nsmul_eq_mul,mul_inv_cancel₀ hj₀]
    exact AddCircle.coe_period (1 : ℝ)
  have hp (x : Cell) : transverseCoverCell j (x+Pi.single i.succ t) = transverseCoverCell j x := by
    funext k
    fin_cases i <;> fin_cases k <;>
      simp [transverseCoverCell,Pi.add_apply,Pi.single_eq_of_ne,ht]
  by_contra hn
  have h := mFourier_neg_eq_one_of_period (fun x => (α (transverseCoverCell j x) : ℂ))
    (Pi.single i.succ t) (fun x => congrArg (fun z => (α z : ℂ)) (hp x))
    (-transverseFundamentalMode i) hn
  rw [neg_neg,mFourier_fundamental,Pi.single_eq_same] at h
  exact ht₀ (fourier_one_eq_one_imp_zero t h)

private def fundamentalPolynomial (ε : ℝ) : C(Cell,ℂ) :=
  ∑ i : Fin 2, ((ε:ℂ)/2) •
    (mFourier (transverseFundamentalMode i)+mFourier (-transverseFundamentalMode i))

private theorem fundamentalPolynomial_apply (ε : ℝ) (x : Cell) :
    fundamentalPolynomial ε x = (transverseFundamentalPerturbation ε x : ℂ) := by
  simp only [fundamentalPolynomial,transverseFundamentalPerturbation,ContinuousMap.sum_apply,
    ContinuousMap.smul_apply,ContinuousMap.add_apply,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_sum,
    Complex.re_eq_add_conj,mFourier_neg,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private def profileFourierFunctional (n : Index) : C(Cell,ℂ) →L[ℂ] ℂ :=
  (coefficientCLM n).comp (ContinuousMap.toLp 2 volume ℂ)

private theorem profileFourierFunctional_apply (n : Index) (f : C(Cell,ℂ)) :
    profileFourierFunctional n f = mFourierCoeff f n := by
  simp only [profileFourierFunctional,ContinuousLinearMap.comp_apply,coefficientCLM_apply,mFourierCoeff_toLp]

private theorem profileFourierFunctional_mode (n m : Index) :
    profileFourierFunctional n (mFourier m) = if n = m then 1 else 0 := by
  change coefficientCLM n (mFourierLp 2 m) = _
  rw [coefficientCLM_apply,← coe_mFourierBasis,← mFourierBasis_repr,HilbertBasis.repr_self,lp.single_apply]
  by_cases h : n = m <;> simp [h]

private theorem fundamentalMode_injective : Function.Injective transverseFundamentalMode := by
  intro i k h
  by_contra hik
  have hh := congrFun h i.succ
  simp [transverseFundamentalMode,Pi.single_eq_of_ne (fun he => hik (Fin.succ_injective _ he))] at hh

private theorem negativeFundamental_ne_fundamental (i k : Fin 2) :
    -transverseFundamentalMode i ≠ transverseFundamentalMode k := by
  intro h
  have hh := congrFun h i.succ
  by_cases hik : i = k
  · subst k
    norm_num [transverseFundamentalMode,Pi.neg_apply] at hh
  · norm_num [transverseFundamentalMode,Pi.neg_apply,
      Pi.single_eq_of_ne (fun he => hik (Fin.succ_injective _ he))] at hh

/-- Both negative fundamental Fourier coefficients are exactly half
the selected real amplitude. -/
theorem transverseFundamentalPerturbation_coeff (ε : ℝ) (i : Fin 2) :
    mFourierCoeff (fun x => (transverseFundamentalPerturbation ε x : ℂ)) (-transverseFundamentalMode i) =
      (ε:ℂ)/2 := by
  simp_rw [← fundamentalPolynomial_apply]
  rw [← profileFourierFunctional_apply,fundamentalPolynomial,map_sum]
  simp only [map_add,map_smul,profileFourierFunctional_mode,smul_eq_mul,negativeFundamental_ne_fundamental,
    ite_false,zero_add,neg_inj, fundamentalMode_injective.eq_iff, mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]

/-- No nonzero pure transverse translation can preserve the perturbed
profile. On the unit torus this excludes every proper transverse period. -/
theorem transverseCover_add_fundamentals_no_short_period
    (α : Cell → ℝ) (hα : Continuous α) {j : ℕ} (hj : 2 ≤ j) {ε : ℝ} (hε : ε ≠ 0)
    (v : Cell) (hv₀ : v 0 = 0)
    (hv : ∀ x, α (transverseCoverCell j (x+v))+transverseFundamentalPerturbation ε (x+v) =
      α (transverseCoverCell j x)+transverseFundamentalPerturbation ε x) : v = 0 := by
  let f : C(Cell,ℂ) := ⟨fun x => (α (transverseCoverCell j x) : ℂ),
    Complex.continuous_ofReal.comp (hα.comp (transverseCoverCell_continuous j))⟩
  let p := fundamentalPolynomial ε
  have hp (x : Cell) : (f+p) x = (α (transverseCoverCell j x)+transverseFundamentalPerturbation ε x : ℝ) := by
    simp only [ContinuousMap.add_apply,p,fundamentalPolynomial_apply,Complex.ofReal_add]
    rfl
  have hper (x : Cell) : (f+p) (x+v) = (f+p) x := by
    rw [hp,hp,hv]
  have hcoeff (i : Fin 2) :
      mFourierCoeff (f+p) (-transverseFundamentalMode i) = (ε:ℂ)/2 := by
    rw [← profileFourierFunctional_apply,map_add,profileFourierFunctional_apply,profileFourierFunctional_apply]
    change mFourierCoeff (fun x => (α (transverseCoverCell j x) : ℂ)) _+mFourierCoeff p _ = _
    rw [repeatCoeff_fundamental_zero α hj i,zero_add]
    rw [show (p : Cell → ℂ) = (fun x => (transverseFundamentalPerturbation ε x : ℂ)) from
      funext (fundamentalPolynomial_apply ε)]
    exact transverseFundamentalPerturbation_coeff ε i
  have ht (i : Fin 2) : v i.succ = 0 := by
    have hn : mFourierCoeff (f+p) (-transverseFundamentalMode i) ≠ 0 := by
      rw [hcoeff]
      exact div_ne_zero (Complex.ofReal_ne_zero.mpr hε) (by norm_num)
    have he := mFourier_neg_eq_one_of_period (f+p) v hper (-transverseFundamentalMode i) hn
    rw [neg_neg,mFourier_fundamental] at he
    exact fourier_one_eq_one_imp_zero _ he
  funext i
  exact Fin.cases hv₀ ht i

private theorem transverseCharacter_smooth (n : Index) :
    ContDiff ℝ ∞ (fun y : Phase => mFourier n (torusProjection y)) := by
  simp only [mFourier,torusProjection,ContinuousMap.coe_mk,fourier_coe_apply]
  apply contDiff_prod
  intro j _
  exact Complex.contDiff_exp.comp
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ j))).div_const _)

theorem transverseFundamentalPerturbation_smooth (ε : ℝ) :
    SmoothPeriodicScalar (fun x => (transverseFundamentalPerturbation ε x : ℂ)) := by
  change ContDiff ℝ ∞ (fun y : Phase => (transverseFundamentalPerturbation ε (torusProjection y) : ℂ))
  simp only [transverseFundamentalPerturbation,Complex.ofReal_mul,Complex.ofReal_sum]
  apply contDiff_const.mul
  apply ContDiff.sum
  intro i _
  exact Complex.ofRealCLM.contDiff.comp
    (Complex.reCLM.contDiff.comp (transverseCharacter_smooth (transverseFundamentalMode i)))

/-- Each positive order axial derivative vanishes and the undifferentiated
perturbation is bounded by twice the amplitude. -/
theorem transverseFundamentalPerturbation_axialBudget (ε : ℝ) (N : ℕ) :
    AxialDerivativesBounded N (2*|ε|) (transverseFundamentalPerturbation ε) := by
  have hder : realCoordinateDeriv 0 (transverseFundamentalPerturbation ε) = 0 := by
    funext x
    have hc : (fun t : ℝ => transverseFundamentalPerturbation ε (x+coordinateShift 0 t)) =
        fun _ => transverseFundamentalPerturbation ε x := by
      funext t
      simp [transverseFundamentalPerturbation,mFourier_fundamental,coordinateShift]
    simp [realCoordinateDeriv,hc]
  have hz (k : ℕ) : (realCoordinateDeriv 0)^[k] (0 : Cell → ℝ) = 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih]
      funext x
      exact deriv_const _ _
  have hb (i : Fin 2) (x : Cell) : |(mFourier (transverseFundamentalMode i) x).re| ≤ 1 := by
    exact (Complex.abs_re_le_norm _).trans_eq (by rw [mFourier_fundamental,fourier_apply,Circle.norm_coe])
  intro k _ x
  cases k with
  | zero =>
    simp only [Function.iterate_zero,id_eq,transverseFundamentalPerturbation,abs_mul]
    calc
      _ ≤ |ε| * ∑ i : Fin 2, |(mFourier (transverseFundamentalMode i) x).re| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
      _ ≤ |ε| * ∑ _ : Fin 2, (1 : ℝ) := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ => hb i x) (abs_nonneg _)
      _ = _ := by norm_num [Fin.sum_univ_two]; ring
  | succ k =>
    rw [Function.iterate_succ_apply,hder,hz,Pi.zero_apply,abs_zero]
    positivity

end PeriodicAcoustic.Class39
