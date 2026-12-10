import PeriodicAcoustic.Class44LowEnergyRankCenter
import PeriodicAcoustic.Class44LowEnergyRankMomentum
import PeriodicAcoustic.Class44TotalRankUnfold
import PeriodicAcoustic.Class44TotalRankWidth

/-! Counting Class 44 small-denominator channels with multiplicity. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped ENNReal ContDiff

namespace PeriodicAcoustic.Class44

open Class41

set_option maxHeartbeats 4000000 in
/-- Each strict window gap contributes its full multiplicity. A count in
one wider window at the center controls the integrated gap. -/
theorem lintegral_shiftedCircleTrialGap_le {β κ E L d q₀ R bmin bmax : ℝ}
    (J : Set ℝ) (hJ : MeasurableSet J) (V B : UnitAddCircle → ℝ) (hV : Continuous V) (hB : Continuous B)
    (hκ : 0 < κ) (hL : 0 ≤ L) (hd : 0 < d) (hbmin : 0 < bmin)
    (hNumMin : ∀ z, bmin ≤ B z) (hNumMax : ∀ z, B z ≤ bmax)
    (hSameSign : ∀ q ∈ J, ∀ r ∈ J, 0 ≤ q*r) (hAway : ∀ q ∈ J, d ≤ |q|)
    (hDrift : ∀ q ∈ J, |q^2-q₀^2| * bmax ≤ R) :
    let Q₀ := shiftedCircleQuadratic (β := β) κ (q₀^2) V B hV hB
    let lo := strictTrialCount Q₀ shiftedCircleMass (E-L-R)
    let hi := closedTrialCount Q₀ shiftedCircleMass (E+L+R)
    let Q (q : ℝ) := shiftedCircleQuadratic (β := β) κ (q^2) V B hV hB
    (∫⁻ q in J, ((strictTrialCount (Q q) shiftedCircleMass (E+L) -
      strictTrialCount (Q q) shiftedCircleMass (E-L) : ℕ) : ℝ≥0∞)) ≤
      ((hi-lo : ℕ) : ℝ≥0∞) * ENNReal.ofReal (L/(bmin*d)) := by
  let Q (q : ℝ) := shiftedCircleQuadratic (β := β) κ (q^2) V B hV hB
  let lower (q : ℝ) := strictTrialCount (Q q) shiftedCircleMass (E-L)
  let upper (q : ℝ) := strictTrialCount (Q q) shiftedCircleMass (E+L)
  have hPair : Measurable (fun q : ℝ => (q,β)) := measurable_id.prodMk measurable_const
  have hLowerM : Measurable lower :=
    (measurable_shiftedCircle_strictTrialCount hκ (E-L) V B hV hB).comp hPair
  have hUpperM : Measurable upper :=
    (measurable_shiftedCircle_strictTrialCount hκ (E+L) V B hV hB).comp hPair
  have hUClosed (q : ℝ) : upper q ≤ closedTrialCount (Q q) shiftedCircleMass (E+L) :=
    trialCount_mono (bddAbove_shiftedCircle_closedTrialDimensions hκ (q^2) (E+L) V B hV hB)
      (fun _ _ h => h.le)
  let lo := strictTrialCount (Q q₀) shiftedCircleMass (E-L-R)
  let hi := closedTrialCount (Q q₀) shiftedCircleMass (E+L+R)
  have hOrdered {s t : ℝ} (hst : s^2 ≤ t^2) (hΔ : (t^2-s^2)*bmax ≤ R)
      (u : ShiftedCircleGraph β) :
      Q s u ≤ Q t u ∧ Q t u ≤ Q s u + R*shiftedCircleMass u := by
    obtain ⟨hlo, hhi⟩ := shiftedCircleQuadratic_affine_bounds κ V B hV hB hNumMin hNumMax hst u
    exact ⟨(le_add_of_nonneg_right (mul_nonneg (mul_nonneg (sub_nonneg.mpr hst) hbmin.le)
      (shiftedCircleMass_nonneg u))).trans hlo,
      hhi.trans (add_le_add_right (mul_le_mul_of_nonneg_right hΔ (shiftedCircleMass_nonneg u)) _)⟩
  have hCenter (q : ℝ) (hq : q ∈ J) : lo ≤ lower q ∧ upper q ≤ hi := by
    have h₁ := hDrift q hq
    have h₂ (u : ShiftedCircleGraph β) :
        Q q₀ u ≤ Q q u + R*shiftedCircleMass u ∧ Q q u ≤ Q q₀ u + R*shiftedCircleMass u := by
      have hR : 0 ≤ R := (mul_nonneg (abs_nonneg _) ((hbmin.le.trans (hNumMin 0)).trans (hNumMax 0))).trans h₁
      have hRmass : 0 ≤ R*shiftedCircleMass u := mul_nonneg hR (shiftedCircleMass_nonneg u)
      rcases le_total (q₀^2) (q^2) with h | h
      · rw [abs_of_nonneg (sub_nonneg.mpr h)] at h₁
        exact ⟨(hOrdered h h₁ u).1.trans (le_add_of_nonneg_right hRmass), (hOrdered h h₁ u).2⟩
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)] at h₁
        exact ⟨(hOrdered h h₁ u).2, (hOrdered h h₁ u).1.trans (le_add_of_nonneg_right hRmass)⟩
    have hlow := strictTrialCount_le_of_shift (Q q₀) (Q q) shiftedCircleMass (E-L-R) R
      (fun u => (h₂ u).2)
    rw [sub_add_cancel] at hlow
    exact ⟨hlow (bddAbove_shiftedCircle_strictTrialDimensions hκ (q^2) (E-L) V B hV hB),
      (hUClosed q).trans (closedTrialCount_le_of_shift (Q q) (Q q₀) shiftedCircleMass (E+L) R
        (fun u => (h₂ u).1)
        (bddAbove_shiftedCircle_closedTrialDimensions hκ (q₀^2) (E+L+R) V B hV hB))⟩
  have hRise (q : ℝ) (_hq : q ∈ J) (r : ℝ) (_hr : r ∈ J)
      (hGap : 2*L < bmin*(r^2-q^2)) : upper r ≤ lower q :=
    strictTrialCount_shiftedCircle_le_of_rise (β := β) (eLo := E-L) (eHi := E+L)
      (q := q) (r := r) hκ hbmin (by linarith only [hL])
      V B hV hB hNumMin hNumMax (by linarith only [hGap])
  exact lintegral_trialGap_le J hJ lower upper lo hi hLowerM hUpperM hbmin hd hSameSign hAway hCenter hRise

/-- The strict trial count gap on the shifted circle graph over two
energy cutoffs, in coordinates (channel momentum, last phase). -/
def shiftedCircleStrictWindowTrialRank (κ lo hi : ℝ)
    (V B : UnitAddCircle → ℝ) (hV : Continuous V) (hB : Continuous B)
    (x : ℝ × ℝ) : ℕ :=
  let Q := shiftedCircleQuadratic (β := x.2) κ (x.1^2) V B hV hB
  strictTrialCount Q shiftedCircleMass hi - strictTrialCount Q shiftedCircleMass lo

theorem measurable_shiftedCircleStrictWindowTrialRank {κ : ℝ} (hκ : 0 < κ) (lo hi : ℝ)
    (V B : UnitAddCircle → ℝ) (hV : Continuous V) (hB : Continuous B) :
    Measurable (shiftedCircleStrictWindowTrialRank κ lo hi V B hV hB) :=
  (measurable_shiftedCircle_strictTrialCount hκ hi V B hV hB).sub
    (measurable_shiftedCircle_strictTrialCount hκ lo V B hV hB)

set_option maxHeartbeats 1200000 in
/-- At energies up to a fixed multiple of the square of the winding
degree, the period-box integral of the near-resonant trial ranks is
at most a fixed multiple of N⁻¹/³. The trial cutoffs surround the closed
shell of width L at energy E after scaling by μ. -/
theorem exists_lowEnergy_shiftedCircle_rankAverage_bound
    (κ μ : ℝ) (hκ : 0 < κ) (hμ : 0 < μ)
    (V B : UnitAddCircle → ℝ) (hV : Continuous V) (hB : Continuous B)
    (hVs : ContDiff ℝ ∞ (fun z : ℝ => V (z : UnitAddCircle)))
    (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle)))
    {A L D wmin W bmin bmax p : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hwmin : 0 < wmin) (hW : 0 ≤ W) (hbmin : 0 < bmin) (hbmax : 0 ≤ bmax)
    (hBmin : ∀ z, bmin ≤ B z) (hBmax : ∀ z, B z ≤ bmax) (hp : 0 < p) :
    ∃ K ≥ 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ E w : ℝ,
      E ≤ A*(N:ℝ)^2 → wmin*N ≤ |w| → |w| ≤ W*N →
      let J := {q : ℝ | |q+w/2| ≤ (D*(N:ℝ)^(1/5:ℝ))*Real.sqrt (E+L+1)/N}
      let lo := μ*E-(μ*L+1)
      let hi := μ*E+(μ*L+1)
      let r := shiftedCircleStrictWindowTrialRank κ lo hi V B hV hB
      let f : ℝ × ℝ → ℝ≥0∞ := {x : ℝ × ℝ | x.1 ∈ J}.indicator (fun x => (r x : ℝ≥0∞))
      (∫⁻ b : ℝ × ℝ, ∑' n : ℤ, f (b.1+p*(n:ℝ),b.2)
        ∂((volume.restrict (Ioc 0 p)).prod (volume.restrict (Ioc 0 p)))) ≤
        ENNReal.ofReal (K*(N:ℝ)^(2/3 : ℝ)/N) := by
  obtain ⟨C,hC,N₀,hN₀,hRange⟩ :=
    exists_lowEnergy_widenedDangerousWindow_bounds hA hL hD hwmin hW hbmax
  let L' := μ*L+1
  have hL' : 0 ≤ L' := by dsimp only [L']; positivity
  obtain ⟨K,hK,hKcount⟩ := exists_uniform_shiftedCircle_wide_center_count κ hκ V B hV hB
    hVs hBs hL' hC hW
  let Cwidth := K*(L'/(bmin*(wmin/4)))
  have hCwidth : 0 ≤ Cwidth := by dsimp only [Cwidth]; positivity
  refine ⟨p*Cwidth, mul_nonneg hp.le hCwidth, N₀, hN₀, ?_⟩
  intro N hN E w hE hlo hhi
  let J := {q : ℝ | |q+w/2| ≤ (D*(N:ℝ)^(1/5:ℝ))*Real.sqrt (E+L+1)/N}
  let q₀ := -w/2
  let d := wmin*N/4
  let R := C*((N:ℝ)^(2/3:ℝ))^2
  let r := shiftedCircleStrictWindowTrialRank κ (μ*E-L') (μ*E+L') V B hV hB
  let f : ℝ × ℝ → ℝ≥0∞ := {x : ℝ × ℝ | x.1 ∈ J}.indicator (fun x => (r x : ℝ≥0∞))
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN₀.trans hN
  have hNpos := zero_lt_one.trans_le hN₁
  have hd : 0 < d := by dsimp only [d]; positivity
  have hq₀ : |q₀| ≤ W*N := by
    dsimp only [q₀]
    rw [abs_div, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (div_le_self (abs_nonneg w) (by norm_num)).trans hhi
  obtain ⟨hSign,hAway,hDrift⟩ := hRange N hN E w hE hlo hhi
  have hJ : MeasurableSet J := (isClosed_le (by fun_prop) continuous_const :
    IsClosed {q : ℝ | |q+w/2| ≤ (D*(N:ℝ)^(1/5:ℝ))*Real.sqrt (E+L+1)/N}).measurableSet
  have hf : Measurable f :=
    (measurable_from_nat.comp (measurable_shiftedCircleStrictWindowTrialRank hκ _ _ V B hV hB)).indicator
      (hJ.preimage measurable_fst)
  have hSections (β : ℝ) :
      (∫⁻ q, f (q,β)) ≤ ENNReal.ofReal (Cwidth*(N:ℝ)^(2/3 : ℝ)/N) := by
    rw [show (fun q => f (q,β)) = J.indicator (fun q => (r (q,β) : ℝ≥0∞)) from rfl,
      lintegral_indicator hJ]
    have hGap := lintegral_shiftedCircleTrialGap_le (β := β) (E := μ*E) (L := L')
      (q₀ := q₀) (R := R) J hJ V B hV hB hκ hL' hd hbmin hBmin hBmax hSign hAway hDrift
    have hEstimate := hKcount N (μ*E) q₀ β hN₁ hq₀
    dsimp only [R, r, shiftedCircleStrictWindowTrialRank] at hGap hEstimate ⊢
    refine hGap.trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ K*(N:ℝ)^(2/3 : ℝ)*(L'/(bmin*d)) :=
        mul_le_mul_of_nonneg_right hEstimate (by positivity)
      _ = _ := by
        dsimp only [d,Cwidth]
        field_simp [hNpos.ne', hbmin.ne', hwmin.ne']
  change (∫⁻ b : ℝ × ℝ, ∑' n : ℤ, f (b.1+p*(n:ℝ),b.2)
    ∂((volume.restrict (Ioc 0 p)).prod (volume.restrict (Ioc 0 p)))) ≤ _
  rw [lintegral_foldedChannelSum_prod_eq hp f hf,
    lintegral_lintegral_swap (μ := (volume : Measure ℝ)) (ν := volume.restrict (Ioc 0 p))
      (f := fun q c => f (q,c)) hf.aemeasurable]
  calc
    _ ≤ ∫⁻ (_ : ℝ) in Ioc 0 p, ENNReal.ofReal (Cwidth*(N:ℝ)^(2/3 : ℝ)/N) :=
      lintegral_mono hSections
    _ = _ := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ Cwidth*(N:ℝ)^(2/3 : ℝ)/N)]
      congr 1
      ring

end PeriodicAcoustic.Class44
