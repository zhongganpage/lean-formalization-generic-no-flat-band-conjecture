import PeriodicAcoustic.Class44TotalRankUnfold
import PeriodicAcoustic.Class44TotalRankWidth

/-! Complementary estimates at small and large first momentum combine
to bound the full expected source rank. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace PeriodicAcoustic.Class44

/-- On both outer momentum half-lines a uniform bound on the number of
indices bounds the integrated trial rank gap. -/
theorem lintegral_outerTrialGap_le (lower upper : ℝ → ℕ) (N : ℕ)
    (hlower : Measurable lower) (hupper : Measurable upper)
    {a d L : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hCap : ∀ q, d < |q| → upper q ≤ N)
    (hRise : ∀ q r, 2*L < a*(r^2-q^2) → upper r ≤ lower q) :
    (∫⁻ q in (Icc (-d) d)ᶜ, ((upper q - lower q : ℕ) : ℝ≥0∞)) ≤
      2 * ((N : ℝ≥0∞) * ENNReal.ofReal (L/(a*d))) := by
  have hneg (q : ℝ) (hq : q ∈ Iio (-d)) : d < |q| := by
    change q < -d at hq
    rw [abs_of_neg (by linarith only [hq,hd])]
    linarith only [hq]
  have hpos (q : ℝ) (hq : q ∈ Ioi d) : d < |q| :=
    hq.trans_le (le_abs_self _)
  have hL := lintegral_trialGap_le (Iio (-d)) measurableSet_Iio lower upper 0 N hlower hupper ha hd
    (fun q hq r hr => mul_nonneg_of_nonpos_of_nonpos
      (by have : q < -d := hq; linarith only [this,hd])
      (by have : r < -d := hr; linarith only [this,hd]))
    (fun q hq => (hneg q hq).le) (fun q hq => ⟨Nat.zero_le _,hCap q (hneg q hq)⟩)
    (fun q _ r _ h => hRise q r h)
  have hR := lintegral_trialGap_le (Ioi d) measurableSet_Ioi lower upper 0 N hlower hupper ha hd
    (fun q hq r hr => mul_nonneg (hd.trans hq).le (hd.trans hr).le)
    (fun q hq => (hpos q hq).le) (fun q hq => ⟨Nat.zero_le _,hCap q (hpos q hq)⟩)
    (fun q _ r _ h => hRise q r h)
  have hdisj : Disjoint (Iio (-d)) (Ioi d) := by
    refine disjoint_left.mpr ?_
    intro q hq hq'
    have hleft : q < -d := hq
    have hright : d < q := hq'
    linarith only [hleft,hright,hd]
  have hCompl : (Icc (-d) d)ᶜ = Iio (-d) ∪ Ioi d := by
    ext q
    simp only [mem_compl_iff,mem_Icc,mem_union,not_and_or,not_le,mem_Iio,mem_Ioi]
  rw [hCompl,lintegral_union measurableSet_Ioi hdisj,two_mul]
  simpa using add_le_add hL hR

/-- The number of candidate indices may grow proportionally to the
energy scale, because the outer momentum width shrinks inversely with
the same scale. -/
theorem lintegral_outerTrialGap_le_of_scale (lower upper : ℝ → ℕ)
    (hlower : Measurable lower) (hupper : Measurable upper)
    {a c s L M : ℝ} (ha : 0 < a) (hc : 0 < c) (hs : 0 < s) (hM : 0 ≤ M)
    (hCap : ∀ q, c*s < |q| → (upper q : ℝ) ≤ M*s)
    (hRise : ∀ q r, 2*L < a*(r^2-q^2) → upper r ≤ lower q) :
    (∫⁻ q in (Icc (-(c*s)) (c*s))ᶜ, ((upper q - lower q : ℕ) : ℝ≥0∞)) ≤
      ENNReal.ofReal (2*M*L/(a*c)) := by
  let N := ⌊M*s⌋₊
  have hN (q : ℝ) (hq : c*s < |q|) : upper q ≤ N := Nat.le_floor (hCap q hq)
  have hNs : (N : ℝ≥0∞) ≤ ENNReal.ofReal (M*s) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (Nat.floor_le (mul_nonneg hM hs.le))
  calc
    _ ≤ 2 * ((N : ℝ≥0∞) * ENNReal.ofReal (L/(a*(c*s)))) :=
      lintegral_outerTrialGap_le lower upper N hlower hupper ha (mul_pos hc hs) hN hRise
    _ ≤ 2 * (ENNReal.ofReal (M*s) * ENNReal.ofReal (L/(a*(c*s)))) := by gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_mul (mul_nonneg hM hs.le),
        show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
      congr 1
      field_simp [ha.ne',hc.ne',hs.ne']

/-- The reciprocal-energy section bound near zero and the uniform
momentum integral away from zero yield a uniform total expected rank.
The right side is independent of the positive energy scale `s`. -/
theorem lintegral_foldedRank_le_of_center_outer
    {p s c A B : ℝ} (hp : 0 < p) (hs : 0 < s) (hA : 0 ≤ A)
    (R : ℝ × ℝ → ℝ≥0∞) (hR : Measurable R)
    (hCenter : ∀ q ∈ Icc (-(c*s)) (c*s),
      (∫⁻ b in Ioc 0 p, R (q,b)) ≤ ENNReal.ofReal (A/s))
    (hOuter : ∀ b ∈ Ioc 0 p,
      (∫⁻ q in (Icc (-(c*s)) (c*s))ᶜ, R (q,b)) ≤ ENNReal.ofReal B) :
    (∫⁻ b : ℝ × ℝ, ∑' n : ℤ, R (b.1+p*(n:ℝ),b.2)
      ∂((volume.restrict (Ioc 0 p)).prod (volume.restrict (Ioc 0 p)))) ≤
    ENNReal.ofReal (2*c*A) + ENNReal.ofReal (p*B) := by
  rw [lintegral_foldedChannelSum_prod_eq hp R hR,
    ← lintegral_add_compl _ (measurableSet_Icc (a := -(c*s)) (b := c*s))]
  apply add_le_add
  · calc
      _ ≤ ∫⁻ _q in Icc (-(c*s)) (c*s), ENNReal.ofReal (A/s) :=
        lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Icc hCenter)
      _ = _ := by
        rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc,
          ← ENNReal.ofReal_mul (div_nonneg hA hs.le)]
        congr 1
        field_simp [hs.ne']; ring
  · rw [lintegral_lintegral_swap (f := fun q b => R (q,b)) hR.aemeasurable]
    calc
      _ ≤ ∫⁻ _b in Ioc 0 p, ENNReal.ofReal B :=
        lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioc hOuter)
      _ = _ := by
        rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,mul_comm,
          ← ENNReal.ofReal_mul hp.le]

/-- Apply the uniform outer rank count to any measurable shell-rank
majorant dominated there by a trial count difference. -/
theorem lintegral_foldedRank_le_of_trialBounds
    {p a s c A L M : ℝ} (hp : 0 < p) (ha : 0 < a) (hs : 0 < s) (hc : 0 < c)
    (hA : 0 ≤ A) (hM : 0 ≤ M)
    (R : ℝ × ℝ → ℝ≥0∞) (hR : Measurable R)
    (lower upper : ℝ × ℝ → ℕ) (hlower : Measurable lower) (hupper : Measurable upper)
    (hCenter : ∀ q ∈ Icc (-(c*s)) (c*s),
      (∫⁻ b in Ioc 0 p, R (q,b)) ≤ ENNReal.ofReal (A/s))
    (hDom : ∀ b ∈ Ioc 0 p, ∀ q, c*s < |q| →
      R (q,b) ≤ ((upper (q,b)-lower (q,b) : ℕ) : ℝ≥0∞))
    (hCap : ∀ b ∈ Ioc 0 p, ∀ q, c*s < |q| → (upper (q,b) : ℝ) ≤ M*s)
    (hRise : ∀ b ∈ Ioc 0 p, ∀ q r, 2*L < a*(r^2-q^2) → upper (r,b) ≤ lower (q,b)) :
    (∫⁻ b : ℝ × ℝ, ∑' n : ℤ, R (b.1+p*(n:ℝ),b.2)
      ∂((volume.restrict (Ioc 0 p)).prod (volume.restrict (Ioc 0 p)))) ≤
    ENNReal.ofReal (2*c*A) + ENNReal.ofReal (p*(2*M*L/(a*c))) := by
  refine lintegral_foldedRank_le_of_center_outer hp hs hA R hR hCenter ?_
  intro b hb
  refine (lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Icc.compl ?_)).trans
    (lintegral_outerTrialGap_le_of_scale (fun q => lower (q,b)) (fun q => upper (q,b))
      (hlower.comp (measurable_id.prodMk measurable_const))
      (hupper.comp (measurable_id.prodMk measurable_const)) ha hc hs hM
      (hCap b hb) (hRise b hb))
  intro q hq
  refine hDom b hb q (lt_abs.mpr ?_)
  simp only [mem_compl_iff,mem_Icc,not_and_or,not_le] at hq
  rcases hq with h | h
  · exact Or.inr (by linarith only [h])
  · exact Or.inl h

/-- A high-energy last-phase section estimate, together with the global
upper trial count and the outer momentum slope, yields a uniform
expected rank for all nonnegative energies. The compact energy region
uses the pointwise upper count. -/
theorem exists_uniform_foldedRank_le_of_highEnergySection
    {p a c L M K E₀ : ℝ} (hp : 0 < p) (ha : 0 < a) (hc : 0 < c)
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hK : 0 ≤ K) (hE₀ : 1 ≤ E₀)
    (R : ℝ → ℝ × ℝ → ℝ≥0∞) (hR : ∀ E, Measurable (R E))
    (lower upper : ℝ → ℝ × ℝ → ℕ)
    (hlower : ∀ E, Measurable (lower E)) (hupper : ∀ E, Measurable (upper E))
    (hDom : ∀ E ≥ 0, ∀ b ∈ Ioc 0 p, ∀ q,
      R E (q,b) ≤ ((upper E (q,b)-lower E (q,b) : ℕ) : ℝ≥0∞))
    (hCap : ∀ E ≥ 0, ∀ b ∈ Ioc 0 p, ∀ q,
      (upper E (q,b) : ℝ) ≤ M*Real.sqrt (E+1))
    (hRise : ∀ E ≥ 0, ∀ b ∈ Ioc 0 p, ∀ q r, 2*L < a*(r^2-q^2) →
      upper E (r,b) ≤ lower E (q,b))
    (hHigh : ∀ E ≥ E₀, ∀ q ∈ Icc (-(c*Real.sqrt (E+1))) (c*Real.sqrt (E+1)),
      (∫⁻ b in Ioc 0 p, R E (q,b)) ≤ ENNReal.ofReal (K/Real.sqrt E)) :
    ∃ C ≥ 0, ∀ E ≥ 0,
      (∫⁻ b : ℝ × ℝ, ∑' n : ℤ, R E (b.1+p*(n:ℝ),b.2)
        ∂((volume.restrict (Ioc 0 p)).prod (volume.restrict (Ioc 0 p)))) ≤ ENNReal.ofReal C := by
  let A := max (2*K) (p*M*(E₀+1))
  have hA : 0 ≤ A := (mul_nonneg (by norm_num) hK).trans (le_max_left _ _)
  refine ⟨2*c*A+p*(2*M*L/(a*c)),by positivity,?_⟩
  intro E hE
  let s := Real.sqrt (E+1)
  have hs : 0 < s := Real.sqrt_pos.mpr (by linarith only [hE])
  have hCenter : ∀ q ∈ Icc (-(c*s)) (c*s),
      (∫⁻ b in Ioc 0 p, R E (q,b)) ≤ ENNReal.ofReal (A/s) := by
    intro q hq
    by_cases hLarge : E₀ ≤ E
    · have hE' : 1 ≤ E := hE₀.trans hLarge
      have hRoot : 0 < Real.sqrt E := Real.sqrt_pos.mpr (zero_lt_one.trans_le hE')
      have hRatio : s ≤ 2*Real.sqrt E := by
        rw [← Real.sqrt_sq (show 0 ≤ 2*Real.sqrt E by positivity)]
        apply Real.sqrt_le_sqrt
        rw [mul_pow,Real.sq_sqrt hE]
        linarith only [hE']
      refine (hHigh E hLarge q hq).trans (ENNReal.ofReal_le_ofReal ?_)
      apply (div_le_div_iff₀ hRoot hs).mpr
      calc
        K*s ≤ (2*K)*Real.sqrt E := by nlinarith only [mul_le_mul_of_nonneg_left hRatio hK]
        _ ≤ A*Real.sqrt E := mul_le_mul_of_nonneg_right (le_max_left _ _) hRoot.le
    · have hSmall : s^2 ≤ E₀+1 := by
        dsimp only [s]
        rw [Real.sq_sqrt (by linarith only [hE])]
        linarith only [lt_of_not_ge hLarge]
      have hPoint (b : ℝ) (hb : b ∈ Ioc 0 p) : R E (q,b) ≤ ENNReal.ofReal (M*s) := by
        refine (hDom E hE b hb q).trans ?_
        rw [← ENNReal.ofReal_natCast]
        apply ENNReal.ofReal_le_ofReal
        have hSub : ((upper E (q,b)-lower E (q,b) : ℕ) : ℝ) ≤ (upper E (q,b):ℝ) := by
          exact_mod_cast Nat.sub_le (upper E (q,b)) (lower E (q,b))
        exact hSub.trans (hCap E hE b hb q)
      refine (lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioc hPoint)).trans ?_
      rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,
        ← ENNReal.ofReal_mul (mul_nonneg hM hs.le)]
      apply ENNReal.ofReal_le_ofReal
      apply (le_div_iff₀ hs).mpr
      have hProd := mul_le_mul_of_nonneg_left hSmall (mul_nonneg hp.le hM)
      nlinarith only [hProd,le_max_right (2*K) (p*M*(E₀+1))]
  rw [ENNReal.ofReal_add (show 0 ≤ 2*c*A by positivity)
    (show 0 ≤ p*(2*M*L/(a*c)) by positivity)]
  exact lintegral_foldedRank_le_of_trialBounds hp ha hs hc hA hM (R E) (hR E)
    (lower E) (upper E) (hlower E) (hupper E) hCenter
    (fun b hb q _ => hDom E hE b hb q) (fun b hb q _ => hCap E hE b hb q)
    (hRise E hE)

end PeriodicAcoustic.Class44
