import PeriodicAcoustic.Class44HighEnergyRankDangerous

/-! At high energy a measurable phase set of order `E^(-1/2)`
covers all occurrences of a shell in the bounded first channels. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped ContDiff ENNReal

namespace PeriodicAcoustic.Class42

open Class35 Class37 Class41 Class43 Class44

attribute [local instance] circleHaarMeasureSpace

set_option maxHeartbeats 1000000 in
/-- A single measurable bad set covers every bounded source channel,
uniformly in the admissible padding. Its measure is proportional to the
radius of the bounded momentum interval and to `E^(-1/2)`. -/
theorem exists_layeredBoundedChannel_badPhase
    (F B : UnitAddCircle → ℝ) (hF : Continuous F) (hB : Continuous B)
    (hFs : ContDiff ℝ ∞ (fun z : ℝ => F (z : UnitAddCircle)))
    (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle)))
    {Bmax Flo Fhi L : ℝ} (hFlo : 0 < Flo) (hFbounds : ∀ z, Flo ≤ F z ∧ F z ≤ Fhi)
    (hBmaxPos : 0 < Bmax) (hB0 : ∀ z, 0 ≤ B z) (hBmax : ∀ z, B z ≤ Bmax) (hL : 0 ≤ L)
    (hG : ∀ i j, Continuous (fun y => layeredTransverseMatrix B 0 F y i j))
    (hGsym : ∀ y i j, layeredTransverseMatrix B 0 F y i j = layeredTransverseMatrix B 0 F y j i)
    (hG₀ : ∀ y (z : TransversePhase), 0 ≤ ∑ i, ∑ j, layeredTransverseMatrix B 0 F y i j*(z i*z j)) :
    ∃ K : ℝ, 0 < K ∧ ∀ E : ℝ, 0 < E → 4*Fhi*K ≤ E → ∀ R ≥ 0, R^2*Bmax ≤ E/2 →
      let p := 2*Real.pi
      let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc 0 p)).prod (volume.restrict (Ioc 0 p))
      ∃ bad : Set (ℝ × ℝ), MeasurableSet bad ∧
        μ bad ≤ ENNReal.ofReal (2*K/Real.sqrt (E/(4*Fhi))) * ENNReal.ofReal (2*R) ∧
        ∀ b ∉ bad, ∀ (m : ℤ), |b.1+p*(m:ℝ)| ≤ R → ∀ d ≥ 0, ∀ (a : ℝ) (ha : 0 < a)
          (hell : RealElliptic (stationaryField (fun _ => d) (layeredTransverseMatrix B 0 F) 0) a),
          E+L < d*p^2 →
          let G := layeredTransverseMatrix B 0 F
          let A := stationaryField (fun _ => d) G 0
          let hA := continuous_boundedField (stationaryField_continuous (fun _ => d) G 0 continuous_const hG)
          let hs := stationaryField_symmetric (fun _ => d) G 0 hGsym
          physicalChannelShell A hA a ha hell hs (linkedPhase ![b.1,b.2] 0 0) (E-L) (E+L) m = ⊥ := by
  obtain ⟨K,hK,hRank⟩ := exists_layeredEnergy_physicalRank_le_freeBand F B hF hB hFs hBs
    hFlo hFbounds hBmaxPos hB0 hBmax hL hG hGsym hG₀
  refine ⟨K,hK,?_⟩
  intro E hE hLarge R hR hRbar p μ
  have hp : 0 < p := by dsimp only [p]; positivity
  let F' (z : ℝ) := F (z : UnitAddCircle)
  let B' (z : ℝ) := B (z : UnitAddCircle)
  let J := Icc (-R) R
  let level (q : ℝ) := E*opticalLength F' (layeredEnergyWeight B' (q^2/E))^2
  let count (b : ℝ × ℝ) := ∑' n : ℤ, (squaredBand (level b.1) K).indicator
    (fun _ => (1 : ℝ≥0∞)) (b.2+p*(n : ℝ))
  let f := (Prod.fst ⁻¹' J).indicator count
  have hLevel : Measurable level := (continuous_layeredEnergyOpticalLevel F' B' E
    hFs.continuous hBs.continuous (fun z => (hFlo.trans_le (hFbounds z).1).ne')).measurable
  have hf : Measurable f := (measurable_foldedSquaredBandCount level hLevel p K).indicator
    (measurableSet_Icc.preimage measurable_fst)
  let folded (b : ℝ × ℝ) := ∑' m : ℤ, f (b.1+p*(m:ℝ),b.2)
  have hfolded : Measurable folded := Measurable.tsum fun m =>
    hf.comp ((measurable_fst.add measurable_const).prodMk measurable_snd)
  let bad : Set (ℝ × ℝ) := {b | 1 ≤ folded b}
  have hbad : MeasurableSet bad := measurableSet_le measurable_const hfolded
  let M := ENNReal.ofReal (2*K/Real.sqrt (E/(4*Fhi)))
  have hqbar {q : ℝ} (hq : q ∈ J) : q^2*Bmax ≤ E/2 := by
    have hq' : |q| ≤ R := abs_le.mpr hq
    have hq₂ := pow_le_pow_left₀ (abs_nonneg q) hq' 2
    rw [sq_abs] at hq₂
    exact (mul_le_mul_of_nonneg_right hq₂ hBmaxPos.le).trans hRbar
  have hMean : (∫⁻ b, folded b ∂μ) ≤ M * ENNReal.ofReal (2*R) := by
    change (∫⁻ b : ℝ × ℝ, ∑' m : ℤ, f (b.1+p*(m:ℝ),b.2)
      ∂((volume.restrict (Ioc 0 p)).prod (volume.restrict (Ioc 0 p)))) ≤ _
    rw [lintegral_foldedChannelSum_prod_eq hp f hf]
    calc
      (∫⁻ q, ∫⁻ b in Ioc 0 p, f (q,b)) ≤ ∫⁻ q, J.indicator (fun _ => M) q := by
        apply lintegral_mono
        intro q
        by_cases hq : q ∈ J
        · rw [indicator_of_mem hq]
          have hEq (b : ℝ) : f (q,b) = count (q,b) :=
            indicator_of_mem (show (q,b) ∈ Prod.fst ⁻¹' J from hq) count
          simp_rw [hEq]
          exact lintegral_layeredEnergy_freeBandCount_le F' B' hFs.continuous hBs.continuous
            hFlo (fun z => hFbounds _) (fun z => hB0 _) (fun z => hBmax _) hp hK.le hE
            (hqbar hq) hLarge
        · rw [indicator_of_notMem hq]
          have hEq (b : ℝ) : f (q,b) = 0 :=
            indicator_of_notMem (show (q,b) ∉ Prod.fst ⁻¹' J from hq) count
          simp_rw [hEq,lintegral_zero]
          exact le_rfl
      _ = M * ENNReal.ofReal (2*R) := by
        rw [lintegral_indicator_const measurableSet_Icc,Real.volume_Icc]
        congr 2
        ring
  refine ⟨bad,hbad,(meas_le_lintegral₀ hfolded.aemeasurable (fun _ hb => hb)).trans hMean,?_⟩
  intro b hb m hm d hd a ha hell hPad G A hA hs
  let S := physicalChannelShell A hA a ha hell hs (linkedPhase ![b.1,b.2] 0 0) (E-L) (E+L) m
  have hq : b.1+p*(m:ℝ) ∈ J := abs_le.mp hm
  obtain ⟨W,hW,hWband⟩ := hRank E hE ![b.1,b.2] m (hqbar hq) d hd a ha hell hPad
  have hW' : (Module.finrank ℂ S : ℝ≥0∞) ≤ count (b.1+p*(m:ℝ),b.2) :=
    natCast_le_foldedFreeBandCount_of_finset W hW hWband
  have hCount : count (b.1+p*(m:ℝ),b.2) = f (b.1+p*(m:ℝ),b.2) :=
    (indicator_of_mem (show (b.1+p*(m:ℝ),b.2) ∈ Prod.fst ⁻¹' J from hq) count).symm
  have hLt : folded b < 1 := lt_of_not_ge hb
  have hSmall : (Module.finrank ℂ S : ℝ≥0∞) < 1 := by
    rw [hCount] at hW'
    exact (hW'.trans (ENNReal.le_tsum m)).trans_lt hLt
  apply Submodule.finrank_eq_zero.mp
  exact Nat.lt_one_iff.mp (by exact_mod_cast hSmall)

end PeriodicAcoustic.Class42
