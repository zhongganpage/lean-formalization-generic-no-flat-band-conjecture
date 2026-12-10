import PeriodicAcoustic.Class56HalfShiftFactor
import PeriodicAcoustic.Class52PhysicalSquares

/-! The literal positive squares have nonnegative signed
anticommutator contributions on the positive outer half of the
normalized half-shifted graph. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Class56

open Class37 Class49 Class52

attribute [local instance] circleHaarMeasureSpace

theorem halfShiftGraphMomentum_real_hasSum (u : formGraph 0) :
    HasSum (fun n : Index => ((n 0 : ℝ)+1/2)*‖mFourierCoeff (formGraphValue 0 u) n‖^2)
      (inner ℂ (formGraphValue 0 u) (halfShiftGraphMomentum u)).re := by
  let f := formGraphValue 0 u
  let g := halfShiftGraphMomentum u
  have h : HasSum (fun n : Index => conj (mFourierCoeff f n)*mFourierCoeff g n)
      (inner ℂ f g) := by
    simpa only [L2.inner_def,RCLike.inner_apply'] using hasSum_prod_mFourierCoeff f g
  apply (Complex.reCLM.hasSum h).congr_fun
  intro n
  symm
  change (conj (mFourierCoeff f n)*mFourierCoeff g n).re =
    ((n 0 : ℝ)+1/2)*‖mFourierCoeff f n‖^2
  rw [show mFourierCoeff g n = _ from halfShiftGraphMomentum_coeff u n]
  rw [mul_left_comm, mul_comm (conj (mFourierCoeff f n)),Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  norm_num [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.div_re]
  left
  norm_num [pow_two,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,f]

/-- The square on the half-shifted graph has exactly the weighted
physical Parseval sum, with the correction determined by the axial hop. -/
theorem characterFactor_normalized_momentum_hasSum (q : Index) (c : ℂ) (hc : ‖c‖ = 1)
    (u : formGraph 0) :
    HasSum (fun n : Index => ((n 0 : ℝ)+1/2-(q 0 : ℝ)/2)*
      ‖mFourierCoeff (characterFactorValue q c (formGraphValue 0 u)) n‖^2)
      (inner ℂ (characterFactorValue q c (formGraphValue 0 u))
        (characterFactorValue q c (halfShiftGraphMomentum u))).re := by
  let w := characterFactorGraph q c u
  let f := formGraphValue 0 w
  have hf : f = characterFactorValue q c (formGraphValue 0 u) := characterFactorGraph_value q c u
  have hm : HasSum (fun n : Index => ‖mFourierCoeff f n‖^2) (‖f‖^2) := by
    rw [← mass_eq_norm,mass_fourierCoeff]
    exact hasSum_sq_mFourierCoeff f
  rw [characterFactor_normalized_momentum_identity q c hc u]
  apply ((halfShiftGraphMomentum_real_hasSum w).sub (hm.mul_left ((q 0 : ℝ)/2))).congr_fun
  intro n
  symm
  change ((n 0 : ℝ)+1/2)*‖mFourierCoeff f n‖^2-(q 0 : ℝ)/2*‖mFourierCoeff f n‖^2 = _
  rw [← hf]
  ring

theorem characterFactor_normalized_momentum_nonneg (q : Index) (c : ℂ)
    (hc : ‖c‖ = 1) (hq0 : 0 ≤ q 0) (hq2 : q 0 ≤ 2) (u : formGraph 0)
    (hu : AxialL2SupportedOn (Ioi (0:ℤ)) (formGraphValue 0 u)) :
    0 ≤ (inner ℂ (characterFactorValue q c (formGraphValue 0 u))
      (characterFactorValue q c (halfShiftGraphMomentum u))).re := by
  have h := characterFactor_normalized_momentum_hasSum q c hc u
  have hv := characterFactor_positiveSupport q c hq0 _ hu
  rw [← h.tsum_eq]
  apply tsum_nonneg
  intro n
  by_cases hn : n 0 ∈ Ioi (0:ℤ)
  · have hn' : (1:ℝ) ≤ n 0 := by
      have hn₁ : (1:ℤ) ≤ n 0 := by
        change (0:ℤ) < n 0 at hn
        omega
      exact_mod_cast hn₁
    have hq' : (q 0:ℝ) ≤ 2 := by exact_mod_cast hq2
    exact mul_nonneg (by linarith only [hn',hq']) (sq_nonneg _)
  · simp [hv n hn]

private theorem characterFactorValue_ae (q : Index) (c : ℂ) (f : CellL2) :
    ∀ᵐ x ∂(volume : Measure Cell),
      characterFactorValue q c f x = (1+c*mFourier q x)*f x := by
  let g := characterL2Mul q f
  filter_upwards [Lp.coeFn_add f (c • g),Lp.coeFn_smul c g,characterL2Mul_ae q f] with x h₀ h₁ h₂
  change g x = mFourier q x*f x at h₂
  change (f+c • g : CellL2) x = _
  rw [h₀,Pi.add_apply,h₁,Pi.smul_apply,smul_eq_mul,h₂]
  ring

private theorem singleFactor_nonneg (j : Fin 5) (q : Index) (c : ℂ)
    (hF : ∀ x : Cell, stencilValue (squareStencil j) x = 1+c*mFourier q x)
    (hc : ‖c‖ = 1) (hq0 : 0 ≤ q 0) (hq2 : q 0 ≤ 2) (u : formGraph 0)
    (hu : AxialL2SupportedOn (Ioi (0:ℤ)) (formGraphValue 0 u)) :
    0 ≤ (inner ℂ (stencilOperator (squareStencil j) (formGraphValue 0 u))
      (stencilOperator (squareStencil j) (halfShiftGraphMomentum u))).re := by
  have h (f : CellL2) : stencilOperator (squareStencil j) f = characterFactorValue q c f := by
    apply Lp.ext
    filter_upwards [stencilOperator_ae (squareStencil j) f, characterFactorValue_ae q c f] with x hx hy
    rw [hx,hy,hF]
  simp only [h]
  exact characterFactor_normalized_momentum_nonneg q c hc hq0 hq2 u hu

private theorem doubleFactor_nonneg (j : Fin 5) (a q : Index) (c d : ℂ)
    (hF : ∀ x : Cell, stencilValue (squareStencil j) x =
      (1+c*mFourier a x)*(1+d*mFourier q x))
    (hd : ‖d‖ = 1) (ha : a 0 = 0) (hq0 : 0 ≤ q 0) (hq2 : q 0 ≤ 2) (u : formGraph 0)
    (hu : AxialL2SupportedOn (Ioi (0:ℤ)) (formGraphValue 0 u)) :
    0 ≤ (inner ℂ (stencilOperator (squareStencil j) (formGraphValue 0 u))
      (stencilOperator (squareStencil j) (halfShiftGraphMomentum u))).re := by
  have h (f : CellL2) :
      stencilOperator (squareStencil j) f = characterFactorValue q d (characterFactorValue a c f) := by
    apply Lp.ext
    filter_upwards [stencilOperator_ae (squareStencil j) f, characterFactorValue_ae a c f,
      characterFactorValue_ae q d (characterFactorValue a c f)] with x hx hy hz
    rw [hx,hz,hy,hF]
    ring
  let v := characterFactorGraph a c u
  have hv : AxialL2SupportedOn (Ioi (0:ℤ)) (formGraphValue 0 v) := by
    rw [characterFactorGraph_value]
    exact characterFactor_positiveSupport a c ha.ge _ hu
  have hp : halfShiftGraphMomentum v = characterFactorValue a c (halfShiftGraphMomentum u) := by
    rw [characterFactorGraph_momentum,ha,Int.cast_zero,zero_smul,add_zero]
  rw [h,h,← characterFactorGraph_value,← hp]
  exact characterFactor_normalized_momentum_nonneg q d hd hq0 hq2 v hv

/-- Every actual Class 52 square has nonnegative contribution to the
positive-side Class 56 normalized signed weak pairing. -/
theorem literalSquare_normalized_momentum_nonneg (j : Fin 5) (u : formGraph 0)
    (hu : AxialL2SupportedOn (Ioi (0:ℤ)) (formGraphValue 0 u)) :
    0 ≤ (inner ℂ (stencilOperator (squareStencil j) (formGraphValue 0 u))
      (stencilOperator (squareStencil j) (halfShiftGraphMomentum u))).re := by
  fin_cases j
  · apply singleFactor_nonneg 0 (g 2 0 1) 1 _ (by norm_num) (by decide +kernel) (by decide +kernel) u hu
    intro x
    simp [stencilValue,squareStencil,mFourier_zero]
  · apply singleFactor_nonneg 1 (g 0 1 0) (-1) _ (by norm_num)
      (by decide +kernel) (by decide +kernel) u hu
    intro x
    simp [stencilValue,squareStencil,mFourier_zero]
  · apply singleFactor_nonneg 2 (g 0 1 1) (-1) _ (by norm_num)
      (by decide +kernel) (by decide +kernel) u hu
    intro x
    simp [stencilValue,squareStencil,mFourier_zero]
  · apply doubleFactor_nonneg 3 (g 0 1 0) (g 1 1 0) (-1) 1 _ (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) u hu
    intro x
    simpa only [neg_one_mul,one_mul,sub_eq_add_neg] using squareStencil_three_value x
  · apply doubleFactor_nonneg 4 (g 0 1 0) (g 1 1 1) (-1) (-Complex.I) _ (by simp)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) u hu
    intro x
    simpa only [neg_one_mul,neg_mul,one_mul,sub_eq_add_neg] using squareStencil_four_value x

end PeriodicAcoustic.Class56
