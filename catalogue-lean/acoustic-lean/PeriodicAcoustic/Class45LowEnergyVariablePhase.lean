import PeriodicAcoustic.Class44LowEnergyRankCenter
import PeriodicAcoustic.Class41ShiftedCircleChannelWidth
import PeriodicAcoustic.Class41ShiftedCircleCountMeasurable
import PeriodicAcoustic.Class45ShiftedCirclePeriodicity
import PeriodicAcoustic.Class45TiltedPhaseSelection

/-! Low-energy phase envelopes with a variable center-window radius.
A larger semiclassical scale absorbs the drift N(M+1), producing the
required square-root dependence on that drift. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped ENNReal ContDiff

namespace PeriodicAcoustic.Class45

open Class37 Class41 Class44

/-- The center count in a window of radius L+R is controlled by the sum
of the original mesh count and the free one-dimensional window count. -/
theorem exists_shiftedCircle_variableCenterCount
    (κ : ℝ) (hκ : 0 < κ) (V B : UnitAddCircle → ℝ)
    (hV : Continuous V) (hB : Continuous B)
    (hVs : ContDiff ℝ ∞ (fun z : ℝ => V (z : UnitAddCircle)))
    (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle)))
    {L W : ℝ} (hL : 0 ≤ L) (hW : 0 ≤ W) :
    ∃ K ≥ 0, ∀ (N E q β R : ℝ), 1 ≤ N → |q| ≤ W*N → 0 ≤ R →
      let Q := shiftedCircleQuadratic (β := β) κ (q^2) V B hV hB
      let lo := strictTrialCount Q shiftedCircleMass (E-L-R)
      let hi := closedTrialCount Q shiftedCircleMass (E+L+R)
      ((hi-lo : ℕ) : ℝ) ≤ K*(N^(2/3:ℝ)+Real.sqrt R) := by
  obtain ⟨K,hK,hCount⟩ := exists_uniform_shiftedCircle_wide_center_count κ hκ V B hV hB
    hVs hBs hL (C := 1) zero_le_one hW
  refine ⟨K,hK,fun N E q β R hN hq hR => ?_⟩
  let T := max N (R^(3/4:ℝ))
  have hNT : N ≤ T := le_max_left _ _
  have hT : 1 ≤ T := hN.trans hNT
  have hPow : (R^(3/4 : ℝ))^(2/3 : ℝ) = Real.sqrt R := by
    rw [← Real.rpow_mul hR,Real.sqrt_eq_rpow]
    norm_num
  have hRoot : Real.sqrt R ≤ T^(2/3:ℝ) := by
    rw [← hPow]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hR _) (le_max_right _ _) (by norm_num)
  have hR' : R ≤ (T^(2/3:ℝ))^2 := by
    simpa only [Real.sq_sqrt hR] using pow_le_pow_left₀ (Real.sqrt_nonneg R) hRoot 2
  have hScale : T^(2/3:ℝ) ≤ N^(2/3:ℝ)+Real.sqrt R := by
    rcases le_total N (R^(3/4:ℝ)) with h | h
    · rw [show T = R^(3/4:ℝ) from max_eq_right h,hPow]
      exact le_add_of_nonneg_left (Real.rpow_nonneg (zero_le_one.trans hN) _)
    · rw [show T = N from max_eq_left h]
      exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
  let Q := shiftedCircleQuadratic (β := β) κ (q^2) V B hV hB
  let lo := strictTrialCount Q shiftedCircleMass (E-L-R)
  let hi := closedTrialCount Q shiftedCircleMass (E+L+R)
  let lo' := strictTrialCount Q shiftedCircleMass (E-L-(T^(2/3:ℝ))^2)
  let hi' := closedTrialCount Q shiftedCircleMass (E+L+(T^(2/3:ℝ))^2)
  have hLo : lo' ≤ lo :=
    trialCount_mono (bddAbove_shiftedCircle_strictTrialDimensions hκ (q^2) (E-L-R) V B hV hB)
      (fun u _ hu => hu.trans_le (mul_le_mul_of_nonneg_right (by linarith only [hR'])
        (shiftedCircleMass_nonneg u)))
  have hHi : hi ≤ hi' :=
    trialCount_mono (bddAbove_shiftedCircle_closedTrialDimensions hκ (q^2) (E+L+(T^(2/3:ℝ))^2) V B hV hB)
      (fun u _ hu => hu.trans (mul_le_mul_of_nonneg_right (by linarith only [hR'])
        (shiftedCircleMass_nonneg u)))
  have hQT : |q| ≤ W*T := hq.trans (mul_le_mul_of_nonneg_left hNT hW)
  have hCountT : ((hi'-lo' : ℕ) : ℝ) ≤ K*T^(2/3:ℝ) := by
    simpa only [Q,lo',hi',one_mul] using hCount T E q β hT hQT
  change ((hi-lo : ℕ) : ℝ) ≤ _
  calc
    _ ≤ ((hi'-lo' : ℕ) : ℝ) := by exact_mod_cast tsub_le_tsub hHi hLo
    _ ≤ K*T^(2/3:ℝ) := hCountT
    _ ≤ _ := mul_le_mul_of_nonneg_left hScale hK

set_option maxHeartbeats 1200000 in
/-- The actual tilted bad phases of a closed circle shell have a Borel
envelope, with variable center drift R and distance d from zero momentum. -/
theorem exists_tilted_shiftedCircle_variablePhaseArea
    (κ : ℝ) (hκ : 0 < κ) (V B : UnitAddCircle → ℝ)
    (hV : Continuous V) (hB : Continuous B)
    (hVs : ContDiff ℝ ∞ (fun z : ℝ => V (z : UnitAddCircle)))
    (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle)))
    {L W bmin bmax : ℝ} (hL : 0 ≤ L) (hW : 0 ≤ W) (hbmin : 0 < bmin)
    (hBmin : ∀ z, bmin ≤ B z) (hBmax : ∀ z, B z ≤ bmax) :
    ∃ K ≥ 0, ∀ (N E q₀ R d c : ℝ), 1 ≤ N → |q₀| ≤ W*N → 0 ≤ R → 0 < d →
      ∀ J : Set ℝ, MeasurableSet J →
        (∀ q ∈ J, ∀ r ∈ J, 0 ≤ q*r) → (∀ q ∈ J, d ≤ |q|) →
        (∀ q ∈ J, |q^2-q₀^2| * bmax ≤ R) →
        ∃ S : Set (ℝ × ℝ), MeasurableSet S ∧
          volume S ≤ ENNReal.ofReal (2*Real.pi*K*(N^(2/3:ℝ)+Real.sqrt R)*((L+1)/(bmin*d))) ∧
          ∀ b₁ ∈ Ioc 0 (2*Real.pi), ∀ b₂ ∈ Ioc 0 (2*Real.pi), ∀ m : ℤ,
            let q := b₁+2*Real.pi*(m:ℝ)
            q ∈ J →
              (∃ e ∈ Icc (E-L) (E+L), ShiftedCirclePresent (b₂+c*q) κ (q^2) V B hV hB e) →
              (b₁,b₂) ∈ S := by
  let p := 2*Real.pi
  have hp : 0 < p := by dsimp only [p]; positivity
  let L' := L+1
  have hL' : 0 ≤ L' := by dsimp only [L']; positivity
  obtain ⟨K,hK,hCount⟩ := exists_shiftedCircle_variableCenterCount κ hκ V B hV hB hVs hBs hL' hW
  refine ⟨K,hK,?_⟩
  intro N E q₀ R d c hN hq₀ hR hd J hJ hSign hAway hDrift
  let Q (β q : ℝ) := shiftedCircleQuadratic (β := β) κ (q^2) V B hV hB
  let lower (β q : ℝ) := strictTrialCount (Q β q) shiftedCircleMass (E-L')
  let upper (β q : ℝ) := strictTrialCount (Q β q) shiftedCircleMass (E+L')
  let H : Set (ℝ × ℝ) := {y | y.2 ∈ J ∧ lower y.1 y.2 < upper y.1 y.2}
  let S := shearedLayeredPhaseBad p (fun q => c*q) H
  let U := K*(N^(2/3:ℝ)+Real.sqrt R)* (L'/(bmin*d))
  have hH : MeasurableSet H := (hJ.preimage measurable_snd).inter <|
    (measurableSet_shiftedCircle_strictCountGap hκ (E-L') (E+L') V B hV hB).preimage
      (measurable_snd.prodMk measurable_fst)
  have hSections (β : ℝ) : volume ((fun q : ℝ => (β,q)) ⁻¹' H) ≤ ENNReal.ofReal U := by
    have hsub : (fun q : ℝ => (β,q)) ⁻¹' H ⊆ {q ∈ J | lower β q <
        closedTrialCount (Q β q) shiftedCircleMass (E+L')} := by
      rintro q ⟨hq,hgap⟩
      have hCmp : upper β q ≤ closedTrialCount (Q β q) shiftedCircleMass (E+L') :=
        trialCount_mono (bddAbove_shiftedCircle_closedTrialDimensions hκ (q^2) (E+L') V B hV hB)
          (fun _ _ h => LT.lt.le h)
      exact ⟨hq,hgap.trans_le hCmp⟩
    have hw := volume_shiftedCircleTrialGapSet_le (β := β) (E := E) (L := L')
      (q₀ := q₀) (R := R) J V B hV hB hκ hL' hd hbmin hBmin hBmax hSign hAway hDrift
    have hn := hCount N E q₀ β R hN hq₀ hR
    dsimp only at hw hn
    refine (measure_mono hsub).trans (hw.trans (ENNReal.ofReal_le_ofReal ?_))
    exact mul_le_mul_of_nonneg_right hn (by positivity)
  have hArea : volume S ≤ ENNReal.ofReal (p*U) := by
    calc
      _ ≤ ((volume.restrict (Ioc 0 p)).prod volume) H :=
        volume_shearedLayeredPhaseBad_le hp (fun q => c*q) (measurable_const.mul measurable_id) hH
      _ = ∫⁻ b, volume ((fun q : ℝ => (b,q)) ⁻¹' H) ∂(volume.restrict (Ioc 0 p)) :=
        Measure.prod_apply hH
      _ ≤ ∫⁻ (_ : ℝ), ENNReal.ofReal U ∂(volume.restrict (Ioc 0 p)) := lintegral_mono hSections
      _ = _ := by
        rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
  refine ⟨S,shearedLayeredPhaseBad_measurable p (fun q => c*q) (measurable_const.mul measurable_id) hH,
    ?_,?_⟩
  · refine hArea.trans_eq ?_
    dsimp only [U,L',p]
    congr 1
    ring
  intro b₁ hb₁ b₂ hb₂ m q hq
  rintro ⟨e,he,hState⟩
  let β := b₂+c*q
  obtain ⟨r,hr⟩ := exists_tiltedPhaseRepresentative hp b₂ q c
  let b := b₂+p*(r:ℝ)+c*q
  have heq : β+2*Real.pi*r = b := by dsimp only [β,b,p]; ring
  have hpresent : ShiftedCirclePresent b κ (q^2) V B hV hB e :=
    heq ▸ shiftedCirclePresent_add_period r hState
  have hh : closedTrialCount (Q b q) shiftedCircleMass e ≤ upper b q :=
    trialCount_mono (bddAbove_shiftedCircle_strictTrialDimensions hκ (q^2) (E+L') V B hV hB)
      (fun u hu h => h.trans_lt (mul_lt_mul_of_pos_right (by dsimp [L']; linarith only [he.2])
        (shiftedCircleMass_pos (u := u) hu)))
  have hg : lower b q < upper b q := (shiftedCircle_strictTrialCount_lt_closedTrialCount_of_present
    hκ (by dsimp [L']; linarith only [he.1]) le_rfl hpresent).trans_le hh
  exact mem_shearedLayeredPhaseBad_of_channel (fun q => c*q) hb₁ hb₂ m r hr ⟨hq,hg⟩

end PeriodicAcoustic.Class45

