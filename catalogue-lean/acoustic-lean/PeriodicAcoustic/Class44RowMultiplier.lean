import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Summability of the first transverse Fourier coefficients of a row
multiplier with three controlled vertical derivatives. -/

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators

namespace PeriodicAcoustic.Class44

local notation "RowCircle" => AddCircle (1 : ℝ)
local instance circleOnePos : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local notation "μc" => (AddCircle.haarAddCircle : Measure RowCircle)

private theorem norm_sq_deriv_interval_bound
    (g p : ℝ → ℂ) (hg : ∀ t, HasDerivAt g (p t) t) (hp : Continuous p)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖g t‖^2 ≤ 2*(∫ s in (0 : ℝ)..1, ‖g s‖^2)+(∫ s in (0 : ℝ)..1, ‖p s‖^2) := by
  let d (s : ℝ) := 2*(g s).re*(p s).re+2*(g s).im*(p s).im
  let w (s : ℝ) := ‖g s‖^2+‖p s‖^2
  have hgc : Continuous g := continuous_iff_continuousAt.mpr (fun s => (hg s).continuousAt)
  have hd (s : ℝ) : HasDerivAt (fun y => ‖g y‖^2) (d s) s := by
    have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hg s)
    have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hg s)
    have he : (fun y : ℝ => ‖g y‖^2) =
        (Complex.reCLM ∘ g)^2+(Complex.imCLM ∘ g)^2 := by
      funext y
      simp only [Pi.add_apply, Pi.pow_apply, Function.comp_apply, Complex.reCLM_apply,
        Complex.imCLM_apply, Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [he]
    simpa only [d, Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      Nat.cast_ofNat, Nat.reduceSub, pow_one] using (hr.pow 2).add (hi.pow 2)
  have hdc : Continuous d := by
    dsimp only [d]
    fun_prop
  have hwc : Continuous w := by
    dsimp only [w]
    fun_prop
  have habs (a b : ℝ) : |2*a*b| ≤ a^2+b^2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith only [sq_nonneg (|a|-|b|), sq_abs a, sq_abs b]
  have hdw (s : ℝ) : ‖d s‖ ≤ w s := by
    rw [Real.norm_eq_abs]
    change |2*(g s).re*(p s).re+2*(g s).im*(p s).im| ≤ ‖g s‖^2+‖p s‖^2
    simp only [Complex.sq_norm, Complex.normSq_apply]
    linarith only [abs_add_le (2*(g s).re*(p s).re) (2*(g s).im*(p s).im),
      habs (g s).re (p s).re, habs (g s).im (p s).im]
  have hdiff (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖g t‖^2 - ‖g s‖^2 ≤ ∫ y in (0 : ℝ)..1, w y := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y) (hdc.intervalIntegrable s t)]
    have hst : uIoc s t ⊆ Ioc (0 : ℝ) 1 := by
      intro y hy
      exact ⟨lt_of_le_of_lt (le_min hs.1 ht.1) hy.1,
        hy.2.trans (max_le hs.2 ht.2)⟩
    calc
      _ ≤ ‖∫ y in s..t, d y‖ := le_abs_self _
      _ ≤ ∫ y in uIoc s t, ‖d y‖ := intervalIntegral.norm_integral_le_integral_norm_uIoc
      _ ≤ ∫ y in uIoc s t, w y := by
        exact integral_mono (intervalIntegrable_iff.mp (hdc.norm.intervalIntegrable s t))
          (intervalIntegrable_iff.mp (hwc.intervalIntegrable s t)) hdw
      _ ≤ ∫ y in Ioc (0 : ℝ) 1, w y := by
        apply setIntegral_mono_set (hwc.intervalIntegrable 0 1).1
        · exact Eventually.of_forall (fun y => add_nonneg (sq_nonneg _) (sq_nonneg _))
        · exact Eventually.of_forall hst
      _ = _ := (intervalIntegral.integral_of_le zero_le_one).symm
  have hAve : (∫ _ in (0 : ℝ)..1, ‖g t‖^2) ≤
      (∫ s in (0 : ℝ)..1, ‖g s‖^2+(∫ y in (0 : ℝ)..1, w y)) :=
    intervalIntegral.integral_mono_on zero_le_one (continuous_const.intervalIntegrable 0 1)
      (((hgc.norm.pow 2).add continuous_const).intervalIntegrable 0 1)
      (fun s hs => by linarith only [hdiff s hs])
  have hGInt : IntervalIntegrable (fun s : ℝ => ‖g s‖^2) volume 0 1 :=
    (hgc.norm.pow 2).intervalIntegrable 0 1
  have hPInt : IntervalIntegrable (fun s : ℝ => ‖p s‖^2) volume 0 1 :=
    (hp.norm.pow 2).intervalIntegrable 0 1
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add hGInt
    (continuous_const.intervalIntegrable 0 1), intervalIntegral.integral_const] at hAve
  have hW : (∫ s in (0 : ℝ)..1, w s) =
      (∫ s in (0 : ℝ)..1, ‖g s‖^2)+(∫ s in (0 : ℝ)..1, ‖p s‖^2) :=
    intervalIntegral.integral_add hGInt hPInt
  rw [hW] at hAve
  simp only [sub_zero, one_smul] at hAve
  linarith only [hAve]

/-- A uniform one-dimensional Sobolev inequality on the normalized circle. -/
theorem circleSup_sq_le_l2_and_derivative
    (g p : C(RowCircle, ℂ))
    (hg : ∀ t : ℝ, HasDerivAt (fun s : ℝ => g (s : RowCircle)) (p (t : RowCircle)) t) :
    ‖g‖^2 ≤ 2*(∫ s : RowCircle, ‖g s‖^2 ∂μc)+(∫ s : RowCircle, ‖p s‖^2 ∂μc) := by
  have h0 : 0 ≤ 2*(∫ s : RowCircle, ‖g s‖^2 ∂μc)+(∫ s : RowCircle, ‖p s‖^2 ∂μc) :=
    add_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _))
      (integral_nonneg fun _ => sq_nonneg _)
  rw [← Real.sq_sqrt h0]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  apply (ContinuousMap.norm_le g (Real.sqrt_nonneg _)).mpr
  intro z
  obtain ⟨t,ht,rfl⟩ := AddCircle.eq_coe_Ico z
  apply (Real.le_sqrt (norm_nonneg _) h0).2
  have h := norm_sq_deriv_interval_bound _ _ hg
    (p.continuous.comp (AddCircle.continuous_mk' 1)) (Ico_subset_Icc_self ht)
  rw [AddCircle.integral_haarAddCircle, AddCircle.integral_haarAddCircle]
  simp only [inv_one, one_smul]
  rw [← AddCircle.intervalIntegral_preimage (1 : ℝ) 0, zero_add,
    ← AddCircle.intervalIntegral_preimage (1 : ℝ) 0, zero_add]
  exact h

/-- Parseval in the first transverse coordinate, restricted to an
arbitrary finite set of output Fourier labels. -/
theorem sum_sq_firstRowCoefficients_le_integral (f : C(RowCircle, ℂ)) (S : Finset ℤ) :
    ∑ h ∈ S, ‖fourierCoeff f h‖^2 ≤ ∫ z : RowCircle, ‖f z‖^2 ∂μc := by
  let u := ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ f
  have h : HasSum (fun h => ‖fourierCoeff f h‖^2) (∫ z : RowCircle, ‖f z‖^2 ∂μc) := by
    have hu := hasSum_sq_fourierCoeff u
    have hcoeff (h : ℤ) : fourierCoeff u h = fourierCoeff f h := fourierCoeff_toLp f h
    have hInt : (∫ z : RowCircle, ‖u z‖^2 ∂AddCircle.haarAddCircle) =
        ∫ z : RowCircle, ‖f z‖^2 ∂AddCircle.haarAddCircle := by
      apply integral_congr_ae
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle f] with z hz
      exact congrArg (fun a : ℂ => ‖a‖^2) hz
    simpa only [hInt, hcoeff] using hu
  exact (h.summable.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans_eq h.tsum_eq

/-- A bounded vertical derivative can be passed through a fixed
first-coordinate Fourier coefficient. The same bound applies before
differentiation for every Fourier character. -/
theorem hasDerivAt_firstRowCoefficient
    (g p : RowCircle → C(RowCircle, ℂ))
    (hg : ∀ (t : ℝ) (x : RowCircle),
      HasDerivAt (fun s : ℝ => g (s : RowCircle) x) (p (t : RowCircle) x) t)
    (B : ℝ) (hB : ∀ z x, ‖p z x‖ ≤ B) (h : ℤ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => fourierCoeff (g (s : RowCircle)) h)
      (fourierCoeff (p (t : RowCircle)) h) t := by
  let F (s : ℝ) (x : RowCircle) := fourier (-h) x * g (s : RowCircle) x
  let D (s : ℝ) (x : RowCircle) := fourier (-h) x * p (s : RowCircle) x
  have hF (s : ℝ) : Continuous (F s) :=
    (fourier (-h)).continuous.mul (g (s : RowCircle)).continuous
  have hD (s : ℝ) : Continuous (D s) :=
    (fourier (-h)).continuous.mul (p (s : RowCircle)).continuous
  have hDom (x : RowCircle) (s : ℝ) : ‖D s x‖ ≤ B := by
    simp only [D, norm_mul, fourier_apply, Circle.norm_coe, one_mul]
    exact hB _ _
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := AddCircle.haarAddCircle) (F := F) (F' := D)
    (x₀ := t) (s := univ) univ_mem (Eventually.of_forall fun s => (hF s).aestronglyMeasurable)
    ((hF t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hD t).aestronglyMeasurable (Eventually.of_forall fun x s _ => hDom x s)
    (integrable_const B) (Eventually.of_forall fun x s _ => (hg s x).const_mul (fourier (-h) x))).2
  simpa only [fourierCoeff, smul_eq_mul, F, D] using hd


/-- A jointly continuous row and its vertical derivatives produce the
continuous Fourier coefficient functions used in the square estimate. -/
theorem continuous_firstRowCoefficient
    (g : RowCircle → C(RowCircle, ℂ))
    (hg : ∀ x, Continuous (fun z => g z x))
    (B : ℝ) (hB : ∀ z x, ‖g z x‖ ≤ B) (h : ℤ) :
    Continuous (fun z => fourierCoeff (g z) h) := by
  let F (z x : RowCircle) := fourier (-h) x * g z x
  have hF (z : RowCircle) : Continuous (F z) :=
    (fourier (-h)).continuous.mul (g z).continuous
  have hBound (z x : RowCircle) : ‖F z x‖ ≤ B := by
    simp only [F, norm_mul, fourier_apply, Circle.norm_coe, one_mul]
    exact hB z x
  have hc := MeasureTheory.continuous_of_dominated
    (μ := AddCircle.haarAddCircle) (F := F) (bound := fun _ => B)
    (fun z => (hF z).aestronglyMeasurable)
    (fun z => Eventually.of_forall (hBound z)) (integrable_const B)
    (Eventually.of_forall fun x => continuous_const.mul (hg x))
  simpa only [fourierCoeff, smul_eq_mul, F] using hc

/-- A quantitative square sum over all retained shifts. The rows for
the first three vertical derivative levels are bounded in the uniform
norm of the circle. -/
theorem sum_firstRow_C2_sq_le
    (f : Fin 4 → RowCircle → C(RowCircle, ℂ))
    (v : Fin 4 → ℤ → C(RowCircle, ℂ))
    (hCoeff : ∀ j h z, v j h z = fourierCoeff (f j z) h)
    (hDeriv : ∀ (j : Fin 3) h (t : ℝ),
      HasDerivAt (fun s : ℝ => v j.castSucc h (s : RowCircle)) (v j.succ h (t : RowCircle)) t)
    (B : Fin 4 → ℝ) (hB : ∀ j z x, ‖f j z x‖ ≤ B j) (S : Finset ℤ) :
    ∑ h ∈ S, ∑ j : Fin 3, ‖v j.castSucc h‖^2 ≤
      ∑ j : Fin 3, (2*(B j.castSucc)^2+(B j.succ)^2) := by
  have hL2 (j : Fin 4) :
      ∑ h ∈ S, ∫ z : RowCircle, ‖v j h z‖^2 ∂μc ≤ (B j)^2 := by
    have hInt (h : ℤ) (_ : h ∈ S) :
        Integrable (fun z : RowCircle => ‖v j h z‖^2) μc :=
      ((v j h).continuous.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← integral_finsetSum S hInt]
    calc
      _ ≤ ∫ z : RowCircle, (B j)^2 ∂μc := by
        apply integral_mono
        · exact integrable_finsetSum S hInt
        · exact integrable_const _
        · intro z
          simp only [hCoeff]
          exact (sum_sq_firstRowCoefficients_le_integral (f j z) S).trans (by
            calc
              _ ≤ ∫ x : RowCircle, (B j)^2 ∂μc := integral_mono
                (((f j z).continuous.norm.pow 2).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _)) (integrable_const _)
                (fun x => pow_le_pow_left₀ (norm_nonneg _) (hB j z x) 2)
              _ = _ := by simp)
      _ = _ := by simp
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  calc
    _ ≤ ∑ h ∈ S, (2*(∫ z : RowCircle, ‖v j.castSucc h z‖^2 ∂μc)+
        (∫ z : RowCircle, ‖v j.succ h z‖^2 ∂μc)) :=
      Finset.sum_le_sum (fun h _ => circleSup_sq_le_l2_and_derivative _ _ (hDeriv j h))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left (hL2 j.castSucc) (by norm_num)) (hL2 j.succ)

/-- The full countable square budget used by the weighted shell estimate. -/
theorem summable_firstRow_C2_sq
    (f : Fin 4 → RowCircle → C(RowCircle, ℂ))
    (v : Fin 4 → ℤ → C(RowCircle, ℂ))
    (hCoeff : ∀ j h z, v j h z = fourierCoeff (f j z) h)
    (hDeriv : ∀ (j : Fin 3) h (t : ℝ),
      HasDerivAt (fun s : ℝ => v j.castSucc h (s : RowCircle)) (v j.succ h (t : RowCircle)) t)
    (B : Fin 4 → ℝ) (hB : ∀ j z x, ‖f j z x‖ ≤ B j) :
    Summable (fun h => ∑ j : Fin 3, ‖v j.castSucc h‖^2) ∧
      (∑' h, ∑ j : Fin 3, ‖v j.castSucc h‖^2) ≤
        ∑ j : Fin 3, (2*(B j.castSucc)^2+(B j.succ)^2) := by
  have hpos : 0 ≤ (fun h => ∑ j : Fin 3, ‖v j.castSucc h‖^2) :=
    fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hsum := sum_firstRow_C2_sq_le f v hCoeff hDeriv B hB
  exact ⟨summable_of_sum_le hpos hsum, Real.tsum_le_of_sum_le hpos hsum⟩

/-- Row labels can be a finite set of pairs of axial trace labels. The
sum over those rows still has a uniform square budget in the first
transverse Fourier shift. -/
theorem summable_finiteAxialRows_C2_sq
    {ι : Type*} (R : Finset ι)
    (f : ι → Fin 4 → RowCircle → C(RowCircle, ℂ))
    (v : ι → Fin 4 → ℤ → C(RowCircle, ℂ))
    (hCoeff : ∀ r ∈ R, ∀ j h z, v r j h z = fourierCoeff (f r j z) h)
    (hDeriv : ∀ r ∈ R, ∀ (j : Fin 3) h (t : ℝ),
      HasDerivAt (fun s : ℝ => v r j.castSucc h (s : RowCircle))
        (v r j.succ h (t : RowCircle)) t)
    (B : ι → Fin 4 → ℝ) (hB : ∀ r ∈ R, ∀ j z x, ‖f r j z x‖ ≤ B r j) :
    Summable (fun h => ∑ r ∈ R, ∑ j : Fin 3, ‖v r j.castSucc h‖^2) ∧
      (∑' h, ∑ r ∈ R, ∑ j : Fin 3, ‖v r j.castSucc h‖^2) ≤
        ∑ r ∈ R, ∑ j : Fin 3, (2*(B r j.castSucc)^2+(B r j.succ)^2) := by
  have hpos : 0 ≤ (fun h => ∑ r ∈ R, ∑ j : Fin 3, ‖v r j.castSucc h‖^2) :=
    fun _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hsum (S : Finset ℤ) :
      ∑ h ∈ S, ∑ r ∈ R, ∑ j : Fin 3, ‖v r j.castSucc h‖^2 ≤
        ∑ r ∈ R, ∑ j : Fin 3, (2*(B r j.castSucc)^2+(B r j.succ)^2) := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum (fun r hr =>
      sum_firstRow_C2_sq_le (f r) (v r) (hCoeff r hr) (hDeriv r hr) (B r) (hB r hr) S)
  exact ⟨summable_of_sum_le hpos hsum, Real.tsum_le_of_sum_le hpos hsum⟩

/-- Concrete vertical derivative levels on the two transverse circles
produce a summable square budget for a finite collection of axial rows. -/
theorem exists_summable_finiteAxialRows_C2_sq
    {ι : Type*} (R : Finset ι)
    (f : ι → Fin 4 → RowCircle × RowCircle → ℂ)
    (hf : ∀ r j, Continuous (f r j))
    (hDeriv : ∀ r ∈ R, ∀ (j : Fin 3) (t : ℝ) (x : RowCircle),
      HasDerivAt (fun s : ℝ => f r j.castSucc ((s : RowCircle), x)) (f r j.succ ((t : RowCircle), x)) t)
    (B : ι → Fin 4 → ℝ) (hB : ∀ r j z x, ‖f r j (z, x)‖ ≤ B r j) :
    ∃ v : ι → Fin 4 → ℤ → C(RowCircle, ℂ),
      (∀ r j h z, v r j h z = fourierCoeff (fun x => f r j (z, x)) h) ∧
      (∀ r ∈ R, ∀ (j : Fin 3) h (t : ℝ),
        HasDerivAt (fun s : ℝ => v r j.castSucc h (s : RowCircle))
          (v r j.succ h (t : RowCircle)) t) ∧
      Summable (fun h => ∑ r ∈ R, ∑ j : Fin 3, ‖v r j.castSucc h‖^2) ∧
      (∑' h, ∑ r ∈ R, ∑ j : Fin 3, ‖v r j.castSucc h‖^2) ≤
        ∑ r ∈ R, ∑ j : Fin 3, (2*(B r j.castSucc)^2+(B r j.succ)^2) := by
  let g (r : ι) (j : Fin 4) (z : RowCircle) : C(RowCircle, ℂ) :=
    ⟨fun x => f r j (z, x), (hf r j).comp (continuous_const.prodMk continuous_id)⟩
  let v (r : ι) (j : Fin 4) (h : ℤ) : C(RowCircle, ℂ) :=
    ⟨fun z => fourierCoeff (g r j z) h,
      continuous_firstRowCoefficient (g r j)
        (fun _ => (hf r j).comp (continuous_id.prodMk continuous_const)) _ (hB r j) h⟩
  have hvDeriv (r : ι) (hr : r ∈ R) (j : Fin 3) (h : ℤ) (t : ℝ) :
      HasDerivAt (fun s : ℝ => v r j.castSucc h (s : RowCircle))
        (v r j.succ h (t : RowCircle)) t :=
    hasDerivAt_firstRowCoefficient (g r j.castSucc) (g r j.succ)
      (hDeriv r hr j) (B r j.succ) (hB r j.succ) h t
  exact ⟨v, fun _ _ _ _ => rfl, hvDeriv,
    summable_finiteAxialRows_C2_sq R g v (fun _ _ _ _ _ => rfl) hvDeriv B (fun r _ => hB r)⟩

end PeriodicAcoustic.Class44

