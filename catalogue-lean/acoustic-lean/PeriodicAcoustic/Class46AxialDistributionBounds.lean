import PeriodicAcoustic.Class39OpticalDerivativeBounds

/-! Smooth periodic integration by parts along the axial circle, and its
exact distributional bounds under weak-star convergence. -/

noncomputable section

open Filter Function MeasureTheory Set UnitAddTorus
open scoped ContDiff Topology

namespace PeriodicAcoustic.Class46

open Class39

attribute [local instance] circleHaarMeasureSpace
local instance axialDistributionCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem realAxialDeriv_smooth {f : Cell → ℝ}
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ))) :
    SmoothPeriodicScalar (fun x => (realCoordinateDeriv 0 f x : ℂ)) :=
  coordinateDeriv_ofReal f hf 0 ▸ hf.coordinateDerivative 0

theorem iteratedRealAxialDeriv_smooth {f : Cell → ℝ}
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ))) (j : ℕ) :
    SmoothPeriodicScalar (fun x => ((realCoordinateDeriv 0)^[j] f x : ℂ)) := by
  induction j with
  | zero => exact hf
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact realAxialDeriv_smooth ih

private theorem realAxialDeriv_translate {f : Cell → ℝ}
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ))) (x : Cell) :
    HasDerivAt (fun t : ℝ => f (x+coordinateShift 0 t)) (realCoordinateDeriv 0 f x) 0 := by
  have h := hf.hasDerivAt_translate x 0 0
  rw [coordinateShift_zero,add_zero,coordinateDeriv_ofReal f hf 0] at h
  simpa only [Function.comp_def,Complex.reCLM_apply,Complex.ofReal_re] using
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h

private theorem realAxialDeriv_mul {f g : Cell → ℝ}
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ)))
    (hg : SmoothPeriodicScalar (fun x => (g x : ℂ))) (x : Cell) :
    realCoordinateDeriv 0 (fun y => f y*g y) x =
      realCoordinateDeriv 0 f x*g x+f x*realCoordinateDeriv 0 g x := by
  have h := ((realAxialDeriv_translate hf x).mul (realAxialDeriv_translate hg x)).deriv
  change deriv (fun t => f (x+coordinateShift 0 t)*g (x+coordinateShift 0 t)) 0 = _ at h
  simpa only [realCoordinateDeriv,coordinateShift_zero,add_zero] using h

private theorem integral_realAxialDeriv_eq_zero {f : Cell → ℝ}
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ))) :
    (∫ x : Cell, realCoordinateDeriv 0 f x) = 0 := by
  have h := hf.fourier_coordinateDeriv 0 (0 : Index)
  rw [coordinateDeriv_ofReal f hf 0] at h
  have h₀ : Complex.ofReal (∫ x : Cell, realCoordinateDeriv 0 f x) = 0 := by
    simpa only [mFourierCoeff,neg_zero,mFourier_zero,ContinuousMap.one_apply,one_smul,
      integral_complex_ofReal,Pi.zero_apply,Int.cast_zero,mul_zero,Complex.ofReal_zero,zero_mul] using h
  exact Complex.ofReal_eq_zero.mp h₀

private theorem integral_mul_realAxialDeriv {f g : Cell → ℝ}
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ)))
    (hg : SmoothPeriodicScalar (fun x => (g x : ℂ))) :
    (∫ x : Cell, f x*realCoordinateDeriv 0 g x) = -(∫ x : Cell, realCoordinateDeriv 0 f x*g x) := by
  have hfg : SmoothPeriodicScalar (fun x => ((f x*g x : ℝ) : ℂ)) := by
    change ContDiff ℝ ∞ (fun z : Phase => ((f (torusProjection z)*g (torusProjection z) : ℝ) : ℂ))
    simpa only [Complex.ofReal_mul,Function.comp_apply] using hf.mul hg
  have h₀ := integral_realAxialDeriv_eq_zero hfg
  have hf' := Complex.continuous_re.comp (realAxialDeriv_smooth hf).continuous
  have hg' := Complex.continuous_re.comp (realAxialDeriv_smooth hg).continuous
  have hfc : Continuous f := Complex.continuous_re.comp hf.continuous
  have hgc : Continuous g := Complex.continuous_re.comp hg.continuous
  have hInt₁ : Integrable (fun x : Cell => realCoordinateDeriv 0 f x*g x) :=
    (hf'.mul hgc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hInt₂ : Integrable (fun x : Cell => f x*realCoordinateDeriv 0 g x) :=
    (hfc.mul hg').integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [realAxialDeriv_mul hf hg] at h₀
  rw [integral_add hInt₁ hInt₂] at h₀
  linarith

/-- Repeated axial differentiation transfers to the smooth test function
with the ordinary distributional sign. -/
theorem integral_mul_iteratedRealAxialDeriv {f g : Cell → ℝ}
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ)))
    (hg : SmoothPeriodicScalar (fun x => (g x : ℂ))) (j : ℕ) :
    (∫ x : Cell, f x*((realCoordinateDeriv 0)^[j] g) x) =
      (-1 : ℝ)^j * ∫ x : Cell, ((realCoordinateDeriv 0)^[j] f) x*g x := by
  induction j generalizing f with
  | zero => simp
  | succ j ih =>
    calc
      _ = -(∫ x : Cell, realCoordinateDeriv 0 f x*((realCoordinateDeriv 0)^[j] g) x) := by
        rw [Function.iterate_succ_apply']
        exact integral_mul_realAxialDeriv hf (iteratedRealAxialDeriv_smooth hg j)
      _ = -((-1 : ℝ)^j * ∫ x : Cell, ((realCoordinateDeriv 0)^[j] (realCoordinateDeriv 0 f)) x*g x) := by
        rw [ih (realAxialDeriv_smooth hf)]
      _ = _ := by rw [Function.iterate_succ_apply,pow_succ]; ring

/-- Difference tests against arbitrary integrable complex functions imply
convergence of the real pairings against each continuous test. -/
theorem tendsto_real_pairing_of_weakStar {ι : Type*} (l : Filter ι)
    (f : ι → Cell → ℝ) (hfi : ∀ i, Integrable (f i) volume)
    (g : Cell → ℝ) (hgi : Integrable g volume)
    (hWeak : ∀ φ : Cell → ℂ, Integrable φ volume →
      Tendsto (fun i => ∫ x : Cell, ((f i x-g x : ℝ) : ℂ)*φ x) l (𝓝 0))
    (ψ : Cell → ℝ) (hψ : Continuous ψ) :
    Tendsto (fun i => ∫ x : Cell, f i x*ψ x) l (𝓝 (∫ x : Cell, g x*ψ x)) := by
  let φ (x : Cell) := (ψ x : ℂ)
  have hφ : Continuous φ := Complex.continuous_ofReal.comp hψ
  have hφi : Integrable φ (volume : Measure Cell) :=
    hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ht := hWeak φ hφi
  simp_rw [φ,← Complex.ofReal_mul,integral_complex_ofReal] at ht
  have ht' : Tendsto (fun i => ∫ x : Cell, (f i x-g x)*ψ x) l (𝓝 0) := by
    simpa only [Function.comp_def,Complex.ofReal_re,Complex.zero_re] using
      (Complex.continuous_re.tendsto 0).comp ht
  obtain ⟨M,_,hM⟩ := (isCompact_range hψ).isBounded.exists_pos_norm_le
  have hProd (u : Cell → ℝ) (hu : Integrable u (volume : Measure Cell)) :
      Integrable (fun x => u x*ψ x) (volume : Measure Cell) := by
    simpa only [mul_comm] using hu.bdd_mul hψ.aestronglyMeasurable
      (Eventually.of_forall fun x => hM _ (mem_range_self x))
  have he (i : ι) : (∫ x : Cell, (f i x-g x)*ψ x) =
      (∫ x : Cell, f i x*ψ x) - ∫ x : Cell, g x*ψ x := by
    simp_rw [sub_mul]
    exact integral_sub (hProd (f i) (hfi i)) (hProd g hgi)
  simp_rw [he] at ht'
  simpa only [sub_add_cancel,zero_add] using ht'.add_const (∫ x : Cell, g x*ψ x)

/-- Weak-star limits retain the exact axial derivative budget in the
distributional test norm, without any smoothness of the limit. -/
theorem abs_integral_iteratedRealAxialDeriv_le_of_weakStar
    {ι : Type*} (l : Filter ι) [l.NeBot]
    (α : ι → Cell → ℝ) (hα : ∀ i, SmoothPeriodicScalar (fun x => (α i x : ℂ)))
    (α₀ : Cell → ℝ) (hα₀ : Integrable α₀ volume) {N : ℕ} {B : ℝ}
    (hBudget : ∀ i, AxialDerivativesBounded N B (α i))
    (hWeak : ∀ φ : Cell → ℂ, Integrable φ volume →
      Tendsto (fun i => ∫ x : Cell, ((α i x-α₀ x : ℝ) : ℂ)*φ x) l (𝓝 0))
    {j : ℕ} (hj : j ≤ N) (φ : Cell → ℝ) (hφ : SmoothPeriodicScalar (fun x => (φ x : ℂ))) :
    |∫ x : Cell, α₀ x*((realCoordinateDeriv 0)^[j] φ) x| ≤ B*∫ x : Cell, |φ x| := by
  have hαc (i : ι) : Continuous (α i) := Complex.continuous_re.comp (hα i).continuous
  have hαi (i : ι) : Integrable (α i) (volume : Measure Cell) :=
    (hαc i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hφc : Continuous φ := Complex.continuous_re.comp hφ.continuous
  have hφi : Integrable φ (volume : Measure Cell) :=
    hφc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hDφ : Continuous ((realCoordinateDeriv 0)^[j] φ) :=
    Complex.continuous_re.comp (iteratedRealAxialDeriv_smooth hφ j).continuous
  have hLim := tendsto_real_pairing_of_weakStar l α hαi α₀ hα₀ hWeak _ hDφ
  refine isClosed_Iic.mem_of_tendsto hLim.abs (Eventually.of_forall fun i => ?_)
  rw [mem_Iic,integral_mul_iteratedRealAxialDeriv (hα i) hφ j,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  calc
    _ ≤ ∫ x : Cell, B*|φ x| := by
      rw [← Real.norm_eq_abs]
      apply norm_integral_le_of_norm_le (hφi.norm.const_mul B)
      exact Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs,abs_mul]
        exact mul_le_mul_of_nonneg_right (hBudget i j hj x) (abs_nonneg _)
    _ = _ := integral_const_mul _ _

end PeriodicAcoustic.Class46
