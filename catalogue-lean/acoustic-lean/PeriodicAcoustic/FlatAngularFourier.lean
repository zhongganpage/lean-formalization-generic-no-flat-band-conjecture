import PeriodicAcoustic.AngularBlockAlgebra
import PeriodicAcoustic.SmoothFourierDecay

/-! The actual smooth Fourier coefficient argument in affine flat coordinates. -/

noncomputable section

open UnitAddTorus MeasureTheory Matrix
open scoped BigOperators

namespace PeriodicAcoustic.AngularBlocks

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private def coeffMap (n : Index) : C(Cell, ℂ) →ₗ[ℂ] ℂ where
  toFun f := mFourierCoeff f n
  map_add' f g := by
    unfold mFourierCoeff
    change (∫ x : Cell, mFourier (-n) x * (f x + g x)) = _
    simp only [smul_eq_mul, mul_add]
    exact integral_add
      (((mFourier (-n)).continuous.mul f.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (((mFourier (-n)).continuous.mul g.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  map_smul' c f := by
    unfold mFourierCoeff
    simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [mul_left_comm (mFourier (-n) _) c, integral_const_mul]

private theorem fourierCoeff_weighted_sum {I : Type*} (s : Finset I) (f : I → C(Cell, ℂ))
    (w : I → ℂ) (n : Index) :
    mFourierCoeff (fun x => ∑ i ∈ s, w i * f i x) n = ∑ i ∈ s, w i * mFourierCoeff (f i) n := by
  have h : (fun x => ∑ i ∈ s, w i * f i x) = ⇑(∑ i ∈ s, w i • f i) := by
    funext x
    simp [ContinuousMap.sum_apply, smul_eq_mul]
  rw [h]
  change coeffMap n (∑ i ∈ s, w i • f i) = _
  simp only [map_sum, map_smul, smul_eq_mul]
  rfl

private theorem nonzero_coordinate_label_zero {f : Cell → ℂ} (hf : SmoothPeriodicScalar f)
    (j : Fin 3) (hP : ∀ x, coordinateDeriv j f x = 0) {n : Index} (hn : n j ≠ 0) :
    mFourierCoeff f n = 0 := by
  have h := hf.fourier_coordinateDeriv j n
  have hzero : mFourierCoeff (coordinateDeriv j f) n = 0 := by
    simp [mFourierCoeff, hP]
  rw [hzero] at h
  have hfac : (((2 * Real.pi * n j : ℝ) : ℂ) * Complex.I) ≠ 0 := by
    apply mul_ne_zero _ Complex.I_ne_zero
    apply Complex.ofReal_ne_zero.mpr
    exact mul_ne_zero (by positivity) (by exact_mod_cast hn)
  exact (mul_eq_zero.mp h.symm).resolve_left hfac

private theorem nonzero_passive_label_zero {f : Cell → ℂ} (hf : SmoothPeriodicScalar f)
    (hP : ∀ x, coordinateDeriv 2 f x = 0) {n : Index} (hn : n 2 ≠ 0) :
    mFourierCoeff f n = 0 := nonzero_coordinate_label_zero hf 2 hP hn

private theorem eq_constant_of_nonzero_fourier_zero {f : Cell → ℂ} (hf : Continuous f)
    (h : ∀ n : Index, n ≠ 0 → mFourierCoeff f n = 0) : ∀ x, f x = mFourierCoeff f 0 := by
  classical
  let F : C(Cell, ℂ) := ⟨f, hf⟩
  have hCoe : mFourierCoeff F = fun n => if n = 0 then mFourierCoeff f 0 else 0 := by
    funext n
    by_cases hn : n = 0
    · subst n
      simp [F]
    · simp [F, hn, h n hn]
  have hsum : Summable (mFourierCoeff F) := by
    rw [hCoe]
    exact (hasSum_ite_eq _ _).summable
  intro x
  have H := hasSum_mFourier_series_apply_of_summable (f := F) hsum x
  simp_rw [hCoe] at H
  have he (n : Index) : ((if n = 0 then mFourierCoeff f 0 else 0) • mFourier n x : ℂ) =
      if n = 0 then mFourierCoeff f 0 else 0 := by
    by_cases hn : n = 0
    · subst n
      simp [mFourier_zero]
    · simp [hn]
  simp only [he] at H
  exact H.unique (hasSum_ite_eq _ _)

private def angularLabel (n : Index) (j : Fin 2) : ℝ := n j.castSucc

private def derivativeFactor : ℂ := (2 * Real.pi : ℝ) * Complex.I

private theorem derivativeFactor_ne_zero : derivativeFactor ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero

private theorem angular_fourier_derivative {f : Cell → ℂ} (hf : SmoothPeriodicScalar f)
    (j : Fin 2) (n : Index) :
    mFourierCoeff (coordinateDeriv j.castSucc f) n =
      derivativeFactor * (angularLabel n j : ℂ) * mFourierCoeff f n := by
  rw [hf.fourier_coordinateDeriv]
  unfold derivativeFactor angularLabel
  push_cast
  ring

/-- In the affine flat case there are no nonconstant smooth principal
coefficients with vanishing Poisson bracket against the reference metric.
The passive third coordinate is only a product lift. -/
theorem flat_quadratic_principal_constant (G : Matrix (Fin 2) (Fin 2) ℝ)
    (hGinv : IsUnit G) (hG : G.IsSymm) (K : Cell → Matrix (Fin 2) (Fin 2) ℂ)
    (hK : ∀ x, (K x).IsSymm)
    (hSmooth : ∀ a b, SmoothPeriodicScalar (fun x => K x a b))
    (hPassive : ∀ a b x, coordinateDeriv 2 (fun y => K y a b) x = 0)
    (hPoisson : ∀ x (ξ : Fin 2 → ℝ), ∑ p : Fin 2 × Fin 2 × Fin 2,
      ((((G *ᵥ ξ) p.1 * ξ p.2.1 * ξ p.2.2 : ℝ) : ℂ) *
        coordinateDeriv p.1.castSucc (fun y => K y p.2.1 p.2.2) x) = 0) :
    ∀ x : Cell, K x = K 0 := by
  classical
  have hNonzero (n : Index) (hn : n ≠ 0) (a b : Fin 2) :
      mFourierCoeff (fun x => K x a b) n = 0 := by
    by_cases hp : n 2 = 0
    · let v := angularLabel n
      have hv : v ≠ 0 := by
        intro he
        apply hn
        funext j
        fin_cases j
        · have h := congrFun he 0
          change (n (0 : Fin 3) : ℝ) = 0 at h
          exact_mod_cast h
        · have h := congrFun he 1
          change (n (1 : Fin 3) : ℝ) = 0 at h
          exact_mod_cast h
        · exact hp
      have hg : G *ᵥ v ≠ 0 := by
        intro he
        apply hv
        exact Matrix.mulVec_injective_iff_isUnit.mpr hGinv (he.trans (Matrix.mulVec_zero _).symm)
      let W : Matrix (Fin 2) (Fin 2) ℂ := fun i j => mFourierCoeff (fun x => K x i j) n
      have hW : W.IsSymm := by
        ext i j
        change mFourierCoeff (fun x => K x j i) n = mFourierCoeff (fun x => K x i j) n
        exact congrArg (fun f => mFourierCoeff f n) (funext fun x => (hK x).apply i j)
      have hzero : W = 0 := by
        apply principal_fourier_coefficient_zero_of_real _ hg W hW
        intro ξ
        let f (p : Fin 2 × Fin 2 × Fin 2) : C(Cell, ℂ) :=
          ⟨coordinateDeriv p.1.castSucc (fun x => K x p.2.1 p.2.2),
            ((hSmooth p.2.1 p.2.2).coordinateDerivative p.1.castSucc).continuous⟩
        let w (p : Fin 2 × Fin 2 × Fin 2) : ℂ := ((G *ᵥ ξ) p.1 * ξ p.2.1 * ξ p.2.2 : ℝ)
        have hSum := fourierCoeff_weighted_sum Finset.univ f w n
        have hL : (fun x => ∑ p, w p * f p x) = 0 := funext fun x => hPoisson x ξ
        have h0 : mFourierCoeff (0 : Cell → ℂ) n = 0 := by
          simp [mFourierCoeff]
        rw [hL, h0] at hSum
        have he (p : Fin 2 × Fin 2 × Fin 2) : mFourierCoeff (f p) n =
            derivativeFactor * (v p.1 : ℂ) * W p.2.1 p.2.2 :=
          angular_fourier_derivative (hSmooth p.2.1 p.2.2) p.1 n
        simp only [he] at hSum
        have hFactor : derivativeFactor * (((G *ᵥ v) ⬝ᵥ ξ : ℝ) : ℂ) *
            ((fun i => (ξ i : ℂ)) ⬝ᵥ (W *ᵥ fun i => (ξ i : ℂ))) =
            ∑ p, w p * (derivativeFactor * (v p.1 : ℂ) * W p.2.1 p.2.2) := by
          have hs : G 1 0 = G 0 1 := hG.apply 0 1
          simp only [w, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.mulVec, dotProduct,
            Complex.ofReal_add, Complex.ofReal_mul, hs]
          ring
        rw [hSum.symm] at hFactor
        rw [mul_assoc] at hFactor
        exact (mul_eq_zero.mp hFactor).resolve_left derivativeFactor_ne_zero
      exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M a b) hzero
    · exact nonzero_passive_label_zero (hSmooth a b) (hPassive a b) hp
  intro x
  ext a b
  have heq := eq_constant_of_nonzero_fourier_zero (hSmooth a b).continuous (fun n hn => hNonzero n hn a b)
  exact (heq x).trans (heq 0).symm

def angularGradient (f : Cell → ℂ) (x : Cell) (i : Fin 2) : ℂ :=
  coordinateDeriv i.castSucc f x

def matrixComplex (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  M.map Complex.ofRealHom

private theorem coefficient_of_weighted_gradient (M : Matrix (Fin 2) (Fin 2) ℝ)
    {f : Cell → ℂ} (hSmooth : SmoothPeriodicScalar f) (i : Fin 2) (n : Index) :
    mFourierCoeff (fun x => (matrixComplex M *ᵥ angularGradient f x) i) n =
      derivativeFactor * (mFourierCoeff f n) * (((M *ᵥ angularLabel n) i : ℝ) : ℂ) := by
  let F (j : Fin 2) : C(Cell, ℂ) := ⟨coordinateDeriv j.castSucc f, (hSmooth.coordinateDerivative j.castSucc).continuous⟩
  let w (j : Fin 2) : ℂ := M i j
  change mFourierCoeff (fun x => ∑ j, w j * F j x) n = _
  rw [fourierCoeff_weighted_sum]
  have he (j : Fin 2) : mFourierCoeff (F j) n =
      derivativeFactor * (angularLabel n j : ℂ) * mFourierCoeff f n := angular_fourier_derivative hSmooth j n
  simp only [he, w, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.ofReal_add, Complex.ofReal_mul]
  ring

private theorem complex_gradient_re (M : Matrix (Fin 2) (Fin 2) ℝ) (g : Fin 2 → ℂ) :
    (fun i => (matrixComplex M *ᵥ g) i |>.re) = M *ᵥ (fun i => (g i).re) := by
  funext i
  simp [matrixComplex, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.mul_re]

private theorem complex_gradient_im (M : Matrix (Fin 2) (Fin 2) ℝ) (g : Fin 2 → ℂ) :
    (fun i => (matrixComplex M *ᵥ g) i |>.im) = M *ᵥ (fun i => (g i).im) := by
  funext i
  simp [matrixComplex, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.mul_im]

/-- The actual potential gradients of compatible constant flat-torus tensors
cross exactly. The nonconstant reference potential supplies its own nonzero
real Fourier label as a common generalized eigenvector. -/
theorem flat_compatible_potential_cross_gradient
    {I : Type*} (G : Matrix (Fin 2) (Fin 2) ℝ)
    (hGinv : IsUnit G) (hG : G.IsSymm) (K : I → Matrix (Fin 2) (Fin 2) ℝ) (hK : ∀ i, (K i).IsSymm)
    (U₀ : Cell → ℂ) (U : I → Cell → ℂ)
    (hU₀ : SmoothPeriodicScalar U₀) (hU : ∀ j, SmoothPeriodicScalar (U j))
    (hPassive : ∀ x, coordinateDeriv 2 U₀ x = 0)
    (hComp : ∀ j x, matrixComplex G *ᵥ angularGradient (U j) x =
      matrixComplex (K j) *ᵥ angularGradient U₀ x) :
    ∀ i j x, matrixComplex (K i) *ᵥ angularGradient (U j) x =
      matrixComplex (K j) *ᵥ angularGradient (U i) x := by
  classical
  have hDet := (Matrix.isUnit_iff_isUnit_det G).mp hGinv
  by_cases hMode : ∃ n : Index, n ≠ 0 ∧ mFourierCoeff U₀ n ≠ 0
  · obtain ⟨n, hn, hnU⟩ := hMode
    have hp : n 2 = 0 := by
      by_contra hne
      exact hnU (nonzero_passive_label_zero hU₀ hPassive hne)
    have hv : angularLabel n ≠ 0 := by
      intro he
      apply hn
      funext i
      fin_cases i
      · have h := congrFun he 0
        change (n (0 : Fin 3) : ℝ) = 0 at h
        exact_mod_cast h
      · have h := congrFun he 1
        change (n (1 : Fin 3) : ℝ) = 0 at h
        exact_mod_cast h
      · exact hp
    have hCoeff (j : I) (i : Fin 2) : mFourierCoeff (U j) n * (((G *ᵥ angularLabel n) i : ℝ) : ℂ) =
        mFourierCoeff U₀ n * (((K j *ᵥ angularLabel n) i : ℝ) : ℂ) := by
      have h := congrArg (fun f : Cell → ℂ => mFourierCoeff f n)
        (funext fun x => congrFun (hComp j x) i)
      rw [coefficient_of_weighted_gradient G (hU j), coefficient_of_weighted_gradient (K j) hU₀,
        mul_assoc, mul_assoc] at h
      exact mul_left_cancel₀ derivativeFactor_ne_zero h
    have hEV (j : I) := real_metric_eigenvector_of_fourier hDet (angularLabel n) hnU (hCoeff j)
    intro i j x
    have hCross := common_metric_eigenvector_cross_commute hG hDet (hK i) (hK j) hv _ _ (hEV i) (hEV j)
    have hRe (j : I) := congrArg (fun g : Fin 2 → ℂ => fun a => (g a).re) (hComp j x)
    have hIm (j : I) := congrArg (fun g : Fin 2 → ℂ => fun a => (g a).im) (hComp j x)
    have hr := crossed_gradients_of_inverse_metric_commute hDet hCross _ _ _
      (by simpa only [complex_gradient_re] using hRe i) (by simpa only [complex_gradient_re] using hRe j)
    have hi := crossed_gradients_of_inverse_metric_commute hDet hCross _ _ _
      (by simpa only [complex_gradient_im] using hIm i) (by simpa only [complex_gradient_im] using hIm j)
    funext a
    apply Complex.ext
    · simpa only [← complex_gradient_re] using congrFun hr a
    · simpa only [← complex_gradient_im] using congrFun hi a
  · push Not at hMode
    have hConst := eq_constant_of_nonzero_fourier_zero hU₀.continuous hMode
    have hG₀ (x : Cell) : angularGradient U₀ x = 0 := by
      funext i
      change coordinateDeriv i.castSucc U₀ x = _
      rw [show U₀ = (fun _ => mFourierCoeff U₀ 0) from funext hConst]
      simp [coordinateDeriv]
    have hComplexUnit : IsUnit (matrixComplex G) :=
      IsUnit.map Complex.ofRealHom.mapMatrix hGinv
    have hGrad (j : I) (x : Cell) : angularGradient (U j) x = 0 := by
      apply Matrix.mulVec_injective_iff_isUnit.mpr hComplexUnit
      rw [hComp, hG₀, Matrix.mulVec_zero, Matrix.mulVec_zero]
    intro i j x
    rw [hGrad, hGrad, Matrix.mulVec_zero, Matrix.mulVec_zero]

/-- Once the cited nonflat classification gives a constant combination of
principal tensors, the compatible potential uses the same coefficients up
to an additive constant. This uses the actual derivatives on the torus. -/
theorem compatible_potential_combination
    (G K₁ K : Cell → Matrix (Fin 2) (Fin 2) ℂ) (hG : ∀ x, IsUnit (G x)) (a b : ℂ)
    (hK : ∀ x, K x = a • G x + b • K₁ x) (U₀ U₁ U : Cell → ℂ)
    (hU₀ : SmoothPeriodicScalar U₀) (hU₁ : SmoothPeriodicScalar U₁) (hU : SmoothPeriodicScalar U)
    (hP₀ : ∀ x, coordinateDeriv 2 U₀ x = 0) (hP₁ : ∀ x, coordinateDeriv 2 U₁ x = 0)
    (hP : ∀ x, coordinateDeriv 2 U x = 0)
    (hComp₁ : ∀ x, G x *ᵥ angularGradient U₁ x = K₁ x *ᵥ angularGradient U₀ x)
    (hComp : ∀ x, G x *ᵥ angularGradient U x = K x *ᵥ angularGradient U₀ x) :
    ∃ c : ℂ, ∀ x, U x = a * U₀ x + b * U₁ x + c := by
  let f (x : Cell) := U x - a * U₀ x - b * U₁ x
  have hf : SmoothPeriodicScalar f :=
    (hU.sub (contDiff_const.mul hU₀)).sub (contDiff_const.mul hU₁)
  have hGrad (x : Cell) : angularGradient U x = a • angularGradient U₀ x + b • angularGradient U₁ x := by
    apply Matrix.mulVec_injective_iff_isUnit.mpr (hG x)
    rw [hComp, hK]
    simp only [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.smul_mulVec, Matrix.mulVec_smul, hComp₁]
  have hder (x : Cell) (j : Fin 3) : coordinateDeriv j f x =
      coordinateDeriv j U x - a * coordinateDeriv j U₀ x - b * coordinateDeriv j U₁ x := by
    have h := ((hU.hasDerivAt_translate x j 0).sub ((hU₀.hasDerivAt_translate x j 0).const_mul a)).sub
      ((hU₁.hasDerivAt_translate x j 0).const_mul b)
    simpa only [coordinateDeriv, coordinateShift_zero, add_zero, f, Pi.sub_def] using h.deriv
  have hvanish (x : Cell) (j : Fin 3) : coordinateDeriv j f x = 0 := by
    fin_cases j
    · change coordinateDeriv 0 f x = 0
      rw [hder]
      have h := congrFun (hGrad x) (0 : Fin 2)
      change coordinateDeriv 0 U x = a * coordinateDeriv 0 U₀ x + b * coordinateDeriv 0 U₁ x at h
      rw [h]
      ring
    · change coordinateDeriv 1 f x = 0
      rw [hder]
      have h := congrFun (hGrad x) (1 : Fin 2)
      change coordinateDeriv 1 U x = a * coordinateDeriv 1 U₀ x + b * coordinateDeriv 1 U₁ x at h
      rw [h]
      ring
    · change coordinateDeriv 2 f x = 0
      rw [hder, hP, hP₀, hP₁, mul_zero, mul_zero, sub_zero, sub_zero]
  have hF (n : Index) (hn : n ≠ 0) : mFourierCoeff f n = 0 := by
    obtain ⟨j, hj⟩ : ∃ j, n j ≠ 0 := by
      by_contra! h
      exact hn (funext h)
    exact nonzero_coordinate_label_zero hf j (fun x => hvanish x j) hj
  refine ⟨mFourierCoeff f 0, fun x => ?_⟩
  have hconst := eq_constant_of_nonzero_fourier_zero hf.continuous hF x
  dsimp [f] at hconst
  linear_combination hconst

end PeriodicAcoustic.AngularBlocks

