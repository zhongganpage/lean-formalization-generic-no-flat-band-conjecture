import PeriodicAcoustic.Class43AxialSector

/-! A finite transverse Fourier polynomial can localize a quadratic integral
to the negative region of a continuous real weight. -/

noncomputable section

open Set MeasureTheory UnitAddTorus

namespace PeriodicAcoustic.Class49

open Class43

attribute [local instance] circleHaarMeasureSpace

local instance rawSignLocalizationCircleHaar : (volume : Measure UnitAddCircle).IsAddHaarMeasure :=
  inferInstanceAs AddCircle.haarAddCircle.IsAddHaarMeasure

private theorem continuous_weightedNormSqIntegral (W : C(TransverseCell, ℝ)) :
    Continuous fun f : C(TransverseCell, ℂ) =>
      ∫ y : TransverseCell, W y * ‖f y‖ ^ 2 := by
  let Q : C(ℂ, ℝ) := ⟨fun z => ‖z‖ ^ 2, continuous_norm.pow 2⟩
  have hQ : Continuous (Q.comp : C(TransverseCell, ℂ) → C(TransverseCell, ℝ)) :=
    ContinuousMap.continuous_postcomp Q
  have hI : Continuous fun g : C(TransverseCell, ℝ) => ∫ y : TransverseCell, g y := by
    have h := (continuous_integral (μ := (volume : Measure TransverseCell)) (G := ℝ)).comp
      (ContinuousMap.toLp 1 (volume : Measure TransverseCell) ℝ).continuous
    refine h.congr fun g => ?_
    exact integral_congr_ae
      (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) (volume : Measure TransverseCell) g)
  exact hI.comp (continuous_const.mul hQ : Continuous fun f => W * Q.comp f)

/-- If the weight is negative at a point of the transverse torus, some
finite transverse Fourier sum has strictly negative weighted squared norm. -/
theorem exists_transverseFourier_sum_integral_neg_of_at
    (W : TransverseCell → ℝ) (hW : Continuous W) {x : TransverseCell} (hneg : W x < 0) :
    ∃ (Q : Finset (Fin 2 → ℤ)) (c : (Fin 2 → ℤ) → ℂ),
      (∫ y : TransverseCell, W y * ‖∑ q ∈ Q, c q * mFourier q y‖ ^ 2) < 0 := by
  let g : C(TransverseCell, ℂ) :=
    ⟨fun y => (max (-W y) 0 : ℝ), Complex.continuous_ofReal.comp (hW.neg.max continuous_const)⟩
  let J (y : TransverseCell) : ℝ := -W y * ‖g y‖ ^ 2
  have hJ : Continuous J := hW.neg.mul (g.continuous.norm.pow 2)
  have hJnonneg : 0 ≤ J := by
    intro y
    by_cases hy : W y ≤ 0
    · exact mul_nonneg (neg_nonneg.mpr hy) (sq_nonneg _)
    · have hwy : -W y ≤ 0 := by linarith
      simp [J, g, max_eq_right hwy]
  have hgx : g x ≠ 0 := by
    change ((max (-W x) 0 : ℝ) : ℂ) ≠ 0
    exact_mod_cast (lt_of_lt_of_le (neg_pos.mpr hneg) (le_max_left (-W x) 0)).ne'
  have hJx : J x ≠ 0 :=
    (mul_pos (neg_pos.mpr hneg) (pow_pos (norm_pos_iff.mpr hgx) 2)).ne'
  have hJpos : 0 < ∫ y : TransverseCell, J y :=
    integral_pos_of_integrable_nonneg_nonzero hJ
      (hJ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hJnonneg hJx
  have hgneg : (∫ y : TransverseCell, W y * ‖g y‖ ^ 2) < 0 := by
    simpa only [J, neg_mul, integral_neg, neg_pos] using hJpos
  let S := Submodule.span ℂ (range (mFourier (d := Fin 2)))
  have hS : Dense (S : Set C(TransverseCell, ℂ)) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr span_mFourier_closure_eq_top
  have hU : IsOpen {f : C(TransverseCell, ℂ) | (∫ y : TransverseCell, W y * ‖f y‖ ^ 2) < 0} :=
    isOpen_lt (continuous_weightedNormSqIntegral ⟨W, hW⟩) continuous_const
  obtain ⟨f, hf, hfneg⟩ := hS.exists_mem_open hU ⟨g, hgneg⟩
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
  have hsum (y : TransverseCell) : f y = ∑ q ∈ c.support, c q * mFourier q y := by
    rw [← hc, Finsupp.sum, ContinuousMap.sum_apply]
    simp only [ContinuousMap.smul_apply, smul_eq_mul]
  change (∫ y : TransverseCell, W y * ‖f y‖ ^ 2) < 0 at hfneg
  exact ⟨c.support, c, by simpa only [hsum] using hfneg⟩

/-- A continuous weight that is negative at the origin admits a finite
transverse Fourier sum with strictly negative weighted squared norm. -/
theorem exists_transverseFourier_sum_integral_neg
    (W : TransverseCell → ℝ) (hW : Continuous W) (hneg : W 0 < 0) :
    ∃ (Q : Finset (Fin 2 → ℤ)) (c : (Fin 2 → ℤ) → ℂ),
      (∫ y : TransverseCell, W y * ‖∑ q ∈ Q, c q * mFourier q y‖ ^ 2) < 0 :=
  exists_transverseFourier_sum_integral_neg_of_at W hW hneg

end PeriodicAcoustic.Class49
