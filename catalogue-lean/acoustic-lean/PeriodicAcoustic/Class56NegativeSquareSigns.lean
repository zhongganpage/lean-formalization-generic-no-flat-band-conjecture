import PeriodicAcoustic.Class56SquareSigns

/-! The negative outer half of the normalized half-shifted graph.
Conjugating an axial Fourier factor reverses its hop and preserves its
paired square, so its output stays in the negative half-lattice. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Class56

open Class37 Class49 Class52

attribute [local instance] circleHaarMeasureSpace

theorem characterFactor_negativeSupport (q : Index) (c : ℂ) (hq : q 0 ≤ 0) (f : CellL2)
    (hf : AxialL2SupportedOn (Iic (-2 : ℤ)) f) :
    AxialL2SupportedOn (Iic (-2 : ℤ)) (characterFactorValue q c f) := by
  intro n hn
  rw [← coefficientCLM_apply n, characterFactorValue, add_apply, one_apply_eq_self,
    smul_apply, map_add, map_smul]
  simp only [coefficientCLM_apply, smul_eq_mul, characterL2Mul_coeff]
  have h : (n-q) 0 ∉ Iic (-2 : ℤ) := by
    change ¬ n 0-q 0 ≤ (-2 : ℤ)
    change ¬ n 0 ≤ (-2 : ℤ) at hn
    omega
  simp only [hf n hn, hf (n-q) h, mul_zero, add_zero]

theorem halfShiftGraphMomentum_real_nonpos (u : formGraph 0)
    (hu : AxialL2SupportedOn (Iic (-2 : ℤ)) (formGraphValue 0 u)) :
    (inner ℂ (formGraphValue 0 u) (halfShiftGraphMomentum u)).re ≤ 0 := by
  rw [← (halfShiftGraphMomentum_real_hasSum u).tsum_eq]
  apply tsum_nonpos
  intro n
  by_cases hn : n 0 ∈ Iic (-2 : ℤ)
  · have hni : n 0 ≤ (-2 : ℤ) := hn
    have hn' : (n 0 : ℝ) ≤ -2 := by exact_mod_cast hni
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hn']) (sq_nonneg _)
  · simp [hu n hn]

theorem characterFactor_normalized_momentum_nonpos (q : Index) (c : ℂ)
    (hc : ‖c‖ = 1) (hq₂ : -2 ≤ q 0) (hq₀ : q 0 ≤ 0) (u : formGraph 0)
    (hu : AxialL2SupportedOn (Iic (-2 : ℤ)) (formGraphValue 0 u)) :
    (inner ℂ (characterFactorValue q c (formGraphValue 0 u))
      (characterFactorValue q c (halfShiftGraphMomentum u))).re ≤ 0 := by
  have h := characterFactor_normalized_momentum_hasSum q c hc u
  have hv := characterFactor_negativeSupport q c hq₀ _ hu
  rw [← h.tsum_eq]
  apply tsum_nonpos
  intro n
  by_cases hn : n 0 ∈ Iic (-2 : ℤ)
  · have hni : n 0 ≤ (-2 : ℤ) := hn
    have hn' : (n 0 : ℝ) ≤ -2 := by exact_mod_cast hni
    have hq' : (-2 : ℝ) ≤ q 0 := by exact_mod_cast hq₂
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hn',hq']) (sq_nonneg _)
  · simp [hv n hn]

private theorem characterFactorValue_ae (q : Index) (c : ℂ) (f : CellL2) :
    ∀ᵐ x ∂(volume : Measure Cell),
      characterFactorValue q c f x = (1+c*mFourier q x)*f x := by
  let g := characterL2Mul q f
  filter_upwards [Lp.coeFn_add f (c • g), Lp.coeFn_smul c g, characterL2Mul_ae q f]
    with x h₀ h₁ h₂
  change g x = mFourier q x*f x at h₂
  change (f+c • g : CellL2) x = _
  rw [h₀, Pi.add_apply, h₁, Pi.smul_apply, smul_eq_mul, h₂]
  ring

/-- Conjugating a scalar Fourier factor preserves its entire paired square. -/
theorem characterFactor_inner_reflect (q : Index) (c : ℂ) (f g : CellL2) :
    inner ℂ (characterFactorValue q c f) (characterFactorValue q c g) =
      inner ℂ (characterFactorValue (-q) (conj c) f) (characterFactorValue (-q) (conj c) g) := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [characterFactorValue_ae q c f, characterFactorValue_ae q c g,
    characterFactorValue_ae (-q) (conj c) f, characterFactorValue_ae (-q) (conj c) g]
    with x hf hg hf' hg'
  have hConj : 1+conj c*mFourier (-q) x = conj (1+c*mFourier q x) := by
    rw [mFourier_neg, map_add, map_mul, map_one]
  rw [hf, hg, hf', hg', hConj, RCLike.inner_apply', RCLike.inner_apply',
    map_mul, map_mul, Complex.conj_conj]
  ring

private theorem singleFactor_apply (j : Fin 5) (q : Index) (c : ℂ)
    (hF : ∀ x : Cell, stencilValue (squareStencil j) x = 1+c*mFourier q x) (f : CellL2) :
    stencilOperator (squareStencil j) f = characterFactorValue q c f := by
  apply Lp.ext
  filter_upwards [stencilOperator_ae (squareStencil j) f, characterFactorValue_ae q c f]
    with x hx hy
  rw [hx, hy, hF]

private theorem singleFactor_nonpos (j : Fin 5) (q : Index) (c : ℂ)
    (hF : ∀ x : Cell, stencilValue (squareStencil j) x = 1+c*mFourier q x)
    (hc : ‖c‖ = 1) (hq₀ : 0 ≤ q 0) (hq₂ : q 0 ≤ 2) (u : formGraph 0)
    (hu : AxialL2SupportedOn (Iic (-2 : ℤ)) (formGraphValue 0 u)) :
    (inner ℂ (stencilOperator (squareStencil j) (formGraphValue 0 u))
      (stencilOperator (squareStencil j) (halfShiftGraphMomentum u))).re ≤ 0 := by
  simp only [singleFactor_apply j q c hF, characterFactor_inner_reflect q c]
  exact characterFactor_normalized_momentum_nonpos (-q) (conj c) (by simpa using hc)
    (by change -2 ≤ -(q 0); omega) (by change -(q 0) ≤ 0; omega) u hu

private theorem doubleFactor_nonpos (j : Fin 5) (a q : Index) (c d : ℂ)
    (hF : ∀ x : Cell, stencilValue (squareStencil j) x =
      (1+c*mFourier a x)*(1+d*mFourier q x))
    (hd : ‖d‖ = 1) (ha : a 0 = 0) (hq₀ : 0 ≤ q 0) (hq₂ : q 0 ≤ 2) (u : formGraph 0)
    (hu : AxialL2SupportedOn (Iic (-2 : ℤ)) (formGraphValue 0 u)) :
    (inner ℂ (stencilOperator (squareStencil j) (formGraphValue 0 u))
      (stencilOperator (squareStencil j) (halfShiftGraphMomentum u))).re ≤ 0 := by
  have h (f : CellL2) :
      stencilOperator (squareStencil j) f = characterFactorValue q d (characterFactorValue a c f) := by
    apply Lp.ext
    filter_upwards [stencilOperator_ae (squareStencil j) f, characterFactorValue_ae a c f,
      characterFactorValue_ae q d (characterFactorValue a c f)] with x hx hy hz
    rw [hx, hz, hy, hF]
    ring
  let v := characterFactorGraph a c u
  have hv : AxialL2SupportedOn (Iic (-2 : ℤ)) (formGraphValue 0 v) := by
    rw [characterFactorGraph_value]
    exact characterFactor_negativeSupport a c ha.le _ hu
  have hp : halfShiftGraphMomentum v = characterFactorValue a c (halfShiftGraphMomentum u) := by
    rw [characterFactorGraph_momentum, ha, Int.cast_zero, zero_smul, add_zero]
  rw [h, h, ← characterFactorGraph_value, ← hp, characterFactor_inner_reflect q d]
  exact characterFactor_normalized_momentum_nonpos (-q) (conj d) (by simpa using hd)
    (by change -2 ≤ -(q 0); omega) (by change -(q 0) ≤ 0; omega) v hv

/-- Each of the original literal squares contributes with the negative
sign on the outer negative block of the half-shifted graph. -/
theorem literalSquare_normalized_momentum_nonpos (j : Fin 5) (u : formGraph 0)
    (hu : AxialL2SupportedOn (Iic (-2 : ℤ)) (formGraphValue 0 u)) :
    (inner ℂ (stencilOperator (squareStencil j) (formGraphValue 0 u))
      (stencilOperator (squareStencil j) (halfShiftGraphMomentum u))).re ≤ 0 := by
  fin_cases j
  · apply singleFactor_nonpos 0 (g 2 0 1) 1 _ (by norm_num) (by decide +kernel) (by decide +kernel) u hu
    intro x
    simp [stencilValue,squareStencil,mFourier_zero]
  · apply singleFactor_nonpos 1 (g 0 1 0) (-1) _ (by norm_num)
      (by decide +kernel) (by decide +kernel) u hu
    intro x
    simp [stencilValue,squareStencil,mFourier_zero]
  · apply singleFactor_nonpos 2 (g 0 1 1) (-1) _ (by norm_num)
      (by decide +kernel) (by decide +kernel) u hu
    intro x
    simp [stencilValue,squareStencil,mFourier_zero]
  · apply doubleFactor_nonpos 3 (g 0 1 0) (g 1 1 0) (-1) 1 _ (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) u hu
    intro x
    simpa only [neg_one_mul,one_mul,sub_eq_add_neg] using squareStencil_three_value x
  · apply doubleFactor_nonpos 4 (g 0 1 0) (g 1 1 1) (-1) (-Complex.I) _ (by simp)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) u hu
    intro x
    simpa only [neg_one_mul,neg_mul,one_mul,sub_eq_add_neg] using squareStencil_four_value x

/-- The dominant original stencil has the paired square of its reversed
axial hop on every pair of physical inputs. -/
theorem dominantSquare_inner_eq_reflectedFactor (f g' : CellL2) :
    inner ℂ (stencilOperator (squareStencil 0) f) (stencilOperator (squareStencil 0) g') =
      inner ℂ (characterFactorValue (-g 2 0 1) 1 f) (characterFactorValue (-g 2 0 1) 1 g') := by
  have hF (x : Cell) : stencilValue (squareStencil 0) x = 1+(1 : ℂ)*mFourier (g 2 0 1) x := by
    simp [stencilValue,squareStencil,mFourier_zero]
  rw [singleFactor_apply 0 _ _ hF, singleFactor_apply 0 _ _ hF, characterFactor_inner_reflect]
  simp

end PeriodicAcoustic.Class56
