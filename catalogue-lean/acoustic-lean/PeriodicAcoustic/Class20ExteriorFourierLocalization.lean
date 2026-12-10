import PeriodicAcoustic.Class20UncappedDistanceWeight

/-! Capped exterior inversion gives exponential localization of an
actual square-summable Fourier kernel vector. -/

noncomputable section

open Set Metric

namespace PeriodicAcoustic.Class20

variable {Γ : Type*} [NormedAddCommGroup Γ]

/-- If the exterior diagonal gap exceeds the exponential shift bound,
each kernel vector has an uncapped exponential distance estimate. -/
theorem exists_exponentiallyLocalizedFourierKernelVector
    (S : Set Γ) (d : Γ → ℂ) (A : Γ → Γ → ℂ) (M : Γ → ℝ)
    {w δ : ℝ} (hw : 0 ≤ w) (hδ : 0 < δ)
    (hGap : ∀ n ∉ S, δ ≤ ‖d n‖)
    (hM : ∀ g, 0 ≤ M g) (hA : ∀ n g, ‖A n g‖ ≤ M g)
    (hSum : Summable (fun g => Real.exp (w*‖g‖)*M g))
    (hSmall : (∑' g, Real.exp (w*‖g‖)*M g) < δ)
    (u : FourierCoefficients Γ)
    (hKernel : ∀ n ∉ S, d n*u n+(∑' g, A n g*u (n-g)) = 0) :
    ∃ v : FourierCoefficients Γ,
      ‖v‖ ≤ ‖u‖/(1-(∑' g, Real.exp (w*‖g‖)*M g)/δ) ∧
      ∀ n : Γ, v n = (Real.exp (w*infDist n S) : ℂ)*u n := by
  classical
  let m (g : Γ) := Real.exp (w*‖g‖)*M g
  let ε := ∑' g, m g
  have hm (g : Γ) : 0 ≤ m g := mul_nonneg (Real.exp_pos _).le (hM g)
  have hε : 0 ≤ ε := tsum_nonneg hm
  have hη₀ : 0 < 1-ε/δ := sub_pos.mpr ((div_lt_one hδ).mpr hSmall)
  apply exists_uncappedDistanceWeight w u (div_nonneg (norm_nonneg _) hη₀.le)
  intro cap hCap
  let c (n : Γ) := cappedDistanceWeight S w cap n
  have hc (n : Γ) : 0 < c n := cappedDistanceWeight_pos S w cap n
  have hcB (n : Γ) : ‖(c n : ℂ)‖ ≤ Real.exp (w*cap) := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hc n)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_right _ _) hw)
  let V := boundedFourierShift (0 : Γ) (fun n => (c n : ℂ))
    (Real.exp (w*cap)) (Real.exp_pos _).le hcB u
  have hV (n : Γ) : V n = (c n : ℂ)*u n := by
    simpa only [V,sub_zero] using
      boundedFourierShift_apply (0 : Γ) (fun n => (c n : ℂ)) _ _ hcB u n
  let p (n : Γ) : ℂ := if n ∈ S then 1 else 0
  let q (n : Γ) : ℂ := if n ∈ S then 0 else (d n)⁻¹
  have hpB (n : Γ) : ‖p n‖ ≤ 1 := by simp only [p]; split <;> simp
  have hdNe (n : Γ) (hn : n ∉ S) : d n ≠ 0 :=
    norm_pos_iff.mp (hδ.trans_le (hGap n hn))
  have hqB (n : Γ) : ‖q n‖ ≤ 1/δ := by
    by_cases hn : n ∈ S
    · simp [q,hn,hδ.le]
    · change ‖if n ∈ S then (0 : ℂ) else (d n)⁻¹‖ ≤ 1/δ
      rw [ite_eq_right hn,norm_inv,one_div]
      exact (inv_le_inv₀ (hδ.trans_le (hGap n hn)) hδ).mpr (hGap n hn)
  let P := boundedFourierShift (0 : Γ) p 1 zero_le_one hpB
  let Q := boundedFourierShift (0 : Γ) q (1/δ) (div_nonneg zero_le_one hδ.le) hqB
  have hPe (f : FourierCoefficients Γ) (n : Γ) : P f n = p n*f n := by
    simpa only [P,sub_zero] using boundedFourierShift_apply (0 : Γ) p _ _ hpB f n
  have hQe (f : FourierCoefficients Γ) (n : Γ) : Q f n = q n*f n := by
    simpa only [Q,sub_zero] using boundedFourierShift_apply (0 : Γ) q _ _ hqB f n
  let A' (n g : Γ) := ((c n/c (n-g) : ℝ) : ℂ)*A n g
  have hA' (n g : Γ) : ‖A' n g‖ ≤ m g := by
    have h := norm_weightedFourierEntry_le S hw cap n (n-g) (A n g)
    rw [dist_eq_norm,sub_sub_cancel] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hA n g) (Real.exp_pos _).le)
  let T (g : Γ) := boundedFourierShift g (fun n => A' n g) (m g) (hm g) (fun n => hA' n g)
  let B := ∑' g, T g
  have hBN : ‖B‖ ≤ ε := (summable_fourierShiftArray A' m hm hA' hSum).2
  have hBe (n : Γ) : B V n = (c n : ℂ)*(∑' g, A n g*u (n-g)) := by
    change (∑' g, T g) V n = _
    rw [fourierShiftArray_apply A' m hm hA' hSum V n,← tsum_mul_left]
    congr 1
    funext g
    rw [hV]
    change (((c n/c (n-g) : ℝ) : ℂ)*A n g)*((c (n-g) : ℂ)*u (n-g)) = _
    rw [Complex.ofReal_div]
    field_simp [Complex.ofReal_ne_zero.mpr (hc (n-g)).ne']
  have hVsplit : V = P u-Q (B V) := by
    apply lp.ext
    funext n
    simp only [lp.coeFn_sub,Pi.sub_apply,hPe,hQe,hBe,hV]
    by_cases hn : n ∈ S
    · simp only [p,q,ite_eq_left hn,one_mul,zero_mul,sub_zero]
      have hc₁ : c n = 1 := cappedDistanceWeight_eq_one hCap hn
      rw [hc₁,Complex.ofReal_one,one_mul]
    · simp only [p,q,ite_eq_right hn,zero_mul,zero_sub]
      have hd : (∑' g, A n g*u (n-g)) = -(d n*u n) := by linear_combination hKernel n hn
      rw [hd]
      field_simp [hdNe n hn]
  have hPO : ‖P‖ ≤ 1 := norm_boundedFourierShift_le (0 : Γ) p _ _ hpB
  have hPN : ‖P u‖ ≤ ‖u‖ :=
    (P.le_opNorm u).trans ((mul_le_mul_of_nonneg_right hPO (norm_nonneg u)).trans_eq (one_mul _))
  have hQN : ‖Q (B V)‖ ≤ (ε/δ)*‖V‖ := by
    calc
      _ ≤ ‖Q‖*‖B V‖ := Q.le_opNorm _
      _ ≤ (1/δ)*(ε*‖V‖) :=
        mul_le_mul (norm_boundedFourierShift_le (0 : Γ) q _ _ hqB)
          ((B.le_opNorm V).trans (mul_le_mul_of_nonneg_right hBN (norm_nonneg _)))
          (norm_nonneg _) (div_nonneg zero_le_one hδ.le)
      _ = _ := by ring
  refine ⟨V,(le_div_iff₀ hη₀).mpr ?_,hV⟩
  have hNorm : ‖V‖ ≤ ‖P u‖+‖Q (B V)‖ := by
    calc
      ‖V‖ = ‖P u-Q (B V)‖ := congrArg norm hVsplit
      _ ≤ _ := norm_sub_le _ _
  linarith [hNorm.trans (add_le_add hPN hQN)]

end PeriodicAcoustic.Class20
