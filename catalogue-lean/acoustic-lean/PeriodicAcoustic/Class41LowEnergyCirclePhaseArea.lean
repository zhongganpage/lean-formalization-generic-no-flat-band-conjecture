import PeriodicAcoustic.Class41ShiftedCircleChannelWidth
import PeriodicAcoustic.Class41ShiftedCircleCenterCount
import PeriodicAcoustic.Class41ShiftedCircleCountMeasurable
import PeriodicAcoustic.Class41LowEnergyMomentumRange
import PeriodicAcoustic.Class37LayeredShearedPhase

/-! The low-energy count gap gives a jointly measurable exceptional
phase set by unfolding the first phase and integrating the second. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped ENNReal ContDiff

namespace PeriodicAcoustic.Class41

open Class37

set_option maxHeartbeats 1200000 in
/-- At low energies there is a measurable phase envelope of area
bounded by a fixed constant times N⁻¹/³. It contains every phase carrying
a weak state in a dangerous source channel. -/
theorem exists_lowEnergy_shiftedCircle_phaseArea_bound
    (κ μ : ℝ) (hκ : 0 < κ) (hμ : 0 < μ)
    (V B : UnitAddCircle → ℝ) (hV : Continuous V) (hB : Continuous B)
    (hVs : ContDiff ℝ ∞ (fun z : ℝ => V (z : UnitAddCircle)))
    (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle)))
    {A L D wmin W bmin bmax p : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hwmin : 0 < wmin) (hW : 0 ≤ W) (hbmin : 0 < bmin) (hbmax : 0 ≤ bmax)
    (hBmin : ∀ z, bmin ≤ B z) (hBmax : ∀ z, B z ≤ bmax) (hp : 0 < p) :
    ∃ K ≥ 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ E w : ℝ,
      E ≤ A*(N:ℝ)^2 → wmin*N ≤ |w| → |w| ≤ W*N →
      ∃ S : Set (ℝ × ℝ), MeasurableSet S ∧
        volume S ≤ ENNReal.ofReal (K*(N:ℝ)^(2/3 : ℝ)/N) ∧
        ∀ b₁ ∈ Ioc 0 p, ∀ b₂ ∈ Ioc 0 p, ∀ m : ℤ,
          let q := b₁+p*(m:ℝ)
          |q+w/2| ≤ D*Real.sqrt (E+L+1)/N →
          (∃ e ∈ Icc (μ*E-μ*L) (μ*E+μ*L),
            ShiftedCirclePresent b₂ κ (q^2) V B hV hB e) → (b₁,b₂) ∈ S := by
  obtain ⟨C,hC,N₀,hN₀,hRange⟩ := exists_lowEnergyDangerousWindow_bounds hA hL hD hwmin hW hbmax
  let L' := μ*L+1
  have hL' : 0 ≤ L' := by dsimp only [L']; positivity
  obtain ⟨K,hK,hKcount⟩ := exists_uniform_shiftedCircle_center_count κ hκ V B hV hB
    hVs hBs hL' hC hW
  let Cwidth := K*(L'/(bmin*(wmin/4)))
  have hCwidth : 0 ≤ Cwidth := by dsimp only [Cwidth]; positivity
  refine ⟨p*Cwidth, mul_nonneg hp.le hCwidth, N₀, hN₀, ?_⟩
  intro N hN E w hE hlo hhi
  let J := {q : ℝ | |q+w/2| ≤ D*Real.sqrt (E+L+1)/N}
  let q₀ := -w/2
  let d := wmin*N/4
  let R := C*N
  let Q (β q : ℝ) := shiftedCircleQuadratic (β := β) κ (q^2) V B hV hB
  let lower (β q : ℝ) := strictTrialCount (Q β q) shiftedCircleMass (μ*E-L')
  let upper (β q : ℝ) := strictTrialCount (Q β q) shiftedCircleMass (μ*E+L')
  let H : Set (ℝ × ℝ) := {y | y.2 ∈ J ∧ lower y.1 y.2 < upper y.1 y.2}
  let S := shearedLayeredPhaseBad p (fun _ => 0) H
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN₀.trans hN
  have hNpos := zero_lt_one.trans_le hN₁
  have hd : 0 < d := by dsimp only [d]; positivity
  have hq₀ : |q₀| ≤ W*N := by
    dsimp only [q₀]
    rw [abs_div, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (div_le_self (abs_nonneg w) (by norm_num)).trans hhi
  obtain ⟨hSign,hAway,hDrift⟩ := hRange N hN E w hE hlo hhi
  have hJ : MeasurableSet J := (isClosed_le (by fun_prop) continuous_const :
    IsClosed {q : ℝ | |q+w/2| ≤ D*Real.sqrt (E+L+1)/N}).measurableSet
  have hH : MeasurableSet H := (hJ.preimage measurable_snd).inter <|
    (measurableSet_shiftedCircle_strictCountGap hκ (μ*E-L') (μ*E+L') V B hV hB).preimage
      (measurable_snd.prodMk measurable_fst)
  have hSections (β : ℝ) :
      volume ((fun q : ℝ => (β,q)) ⁻¹' H) ≤
        ENNReal.ofReal (Cwidth*(N:ℝ)^(2/3 : ℝ)/N) := by
    have hsub : (fun q : ℝ => (β,q)) ⁻¹' H ⊆ {q ∈ J | lower β q <
        closedTrialCount (Q β q) shiftedCircleMass (μ*E+L')} := by
      rintro q ⟨hq,hgap⟩
      have hCmp : upper β q ≤ closedTrialCount (Q β q) shiftedCircleMass (μ*E+L') :=
        trialCount_mono (bddAbove_shiftedCircle_closedTrialDimensions hκ (q^2) (μ*E+L') V B hV hB)
          (fun _ _ h => LT.lt.le h)
      exact ⟨hq,hgap.trans_le hCmp⟩
    have hW₀ := volume_shiftedCircleTrialGapSet_le (β := β) (E := μ*E) (L := L')
      (q₀ := q₀) (R := R) J V B hV hB hκ hL' hd hbmin hBmin hBmax hSign hAway hDrift
    have hEstimate := hKcount N (μ*E) q₀ β hN₁ hq₀
    dsimp only at hEstimate hW₀
    refine (measure_mono hsub).trans (hW₀.trans (ENNReal.ofReal_le_ofReal ?_))
    calc
      _ ≤ K*(N:ℝ)^(2/3 : ℝ)*(L'/(bmin*d)) := by
         exact mul_le_mul_of_nonneg_right hEstimate (by positivity)
      _ = _ := by
        dsimp only [d,Cwidth]
        field_simp [hNpos.ne', hbmin.ne', hwmin.ne']
  have hArea : volume S ≤ ENNReal.ofReal ((p*Cwidth)*(N:ℝ)^(2/3 : ℝ)/N) := by
    calc
      _ ≤ ((volume.restrict (Ioc 0 p)).prod volume) H :=
        volume_shearedLayeredPhaseBad_le hp (fun _ => 0) measurable_const hH
      _ = ∫⁻ b, volume ((fun q : ℝ => (b,q)) ⁻¹' H) ∂(volume.restrict (Ioc 0 p)) :=
        Measure.prod_apply hH
      _ ≤ ∫⁻ (_ : ℝ), ENNReal.ofReal (Cwidth*(N:ℝ)^(2/3 : ℝ)/N) ∂(volume.restrict (Ioc 0 p)) :=
        lintegral_mono hSections
      _ = _ := by
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
  refine ⟨S, shearedLayeredPhaseBad_measurable p (fun _ => 0) measurable_const hH, hArea, ?_⟩
  intro b₁ hb₁ b₂ hb₂ m q hq
  rintro ⟨e,he,hState⟩
  have hh : closedTrialCount (Q b₂ q) shiftedCircleMass e ≤ upper b₂ q :=
    trialCount_mono (bddAbove_shiftedCircle_strictTrialDimensions hκ (q^2) (μ*E+L') V B hV hB)
      (fun u hu hh => hh.trans_lt (mul_lt_mul_of_pos_right (by dsimp [L']; linarith only [he.2])
        (shiftedCircleMass_pos (u := u) hu)))
  have hg : lower b₂ q < upper b₂ q := (shiftedCircle_strictTrialCount_lt_closedTrialCount_of_present
    hκ (by dsimp [L']; linarith only [he.1]) le_rfl hState).trans_le hh
  apply mem_shearedLayeredPhaseBad_of_channel (fun _ => 0) hb₁ hb₂ m (0 : ℤ)
  · simpa using hb₂
  · simpa using (show (b₂,q) ∈ H from ⟨hq,hg⟩)

end PeriodicAcoustic.Class41