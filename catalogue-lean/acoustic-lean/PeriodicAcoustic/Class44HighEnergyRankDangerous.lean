import PeriodicAcoustic.Class44HighEnergyRankAverage
import PeriodicAcoustic.Class44HighEnergyRankPhysical
import PeriodicAcoustic.Class44TotalRankMajorant
import PeriodicAcoustic.Class41EnergyPhaseJoint

/-! The jointly measurable free rank bound unfolds in the first
phase, so the high-energy count over dangerous momenta is proportional
to their interval length. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace PeriodicAcoustic.Class44

open Class35 Class37 Class41 Class43 UnitAddTorus

attribute [local instance] circleHaarMeasureSpace

/-- The mean physical rank over an above-barrier momentum set is
bounded by its length times the one-dimensional expected free rank.
This covers all folded channel labels simultaneously. -/
theorem lintegral_foldedRank_on_aboveBarrier_le (F B : ℝ → ℝ) {Bmax Flo Fhi p K E : ℝ}
    (hF : Continuous F) (hB : Continuous B) (hFlo : 0 < Flo)
    (hFbounds : ∀ z, Flo ≤ F z ∧ F z ≤ Fhi)
    (hB0 : ∀ z, 0 ≤ B z) (hBmax : ∀ z, B z ≤ Bmax) (hp : 0 < p)
    (hK : 0 ≤ K) (hE : 0 < E) (hLarge : 4*Fhi*K ≤ E)
    (J : Set ℝ) (hJ : MeasurableSet J) (hBarrier : ∀ q ∈ J, q^2*Bmax ≤ E/2)
    (r : ℝ × ℝ → ℤ → ℕ)
    (hRank : ∀ (b : ℝ × ℝ) (m : ℤ), b.1+p*(m : ℝ) ∈ J →
      ∃ S : Finset ℤ, r b m ≤ S.card ∧ ∀ n ∈ S,
        |(b.2+p*(n : ℝ))^2-E*opticalLength F
          (layeredEnergyWeight B ((b.1+p*(m : ℝ))^2/E))^2| ≤ K) :
    (∫⁻ b : ℝ × ℝ, ∑' m : ℤ, J.indicator (fun _ => (r b m : ℝ≥0∞)) (b.1+p*(m : ℝ))
      ∂((volume.restrict (Ioc 0 p)).prod (volume.restrict (Ioc 0 p)))) ≤
      ENNReal.ofReal (2*K/Real.sqrt (E/(4*Fhi)))*volume J := by
  let level (q : ℝ) := E*opticalLength F (layeredEnergyWeight B (q^2/E))^2
  let count (b : ℝ × ℝ) := ∑' n : ℤ, (squaredBand (level b.1) K).indicator
    (fun _ => (1 : ℝ≥0∞)) (b.2+p*(n : ℝ))
  let f := (Prod.fst ⁻¹' J).indicator count
  have hLevel : Measurable level := (continuous_layeredEnergyOpticalLevel F B E hF hB
    (fun z => (hFlo.trans_le (hFbounds z).1).ne')).measurable
  have hf : Measurable f := (measurable_foldedSquaredBandCount level hLevel p K).indicator
    (hJ.preimage measurable_fst)
  have hPoint (b : ℝ × ℝ) (m : ℤ) : J.indicator (fun _ => (r b m : ℝ≥0∞)) (b.1+p*(m : ℝ)) ≤
      f (b.1+p*(m : ℝ),b.2) := by
    by_cases hq : b.1+p*(m : ℝ) ∈ J
    · obtain ⟨S,hr,hS⟩ := hRank b m hq
      rw [indicator_of_mem hq]
      change _ ≤ (Prod.fst ⁻¹' J).indicator count (b.1+p*(m : ℝ),b.2)
      rw [indicator_of_mem (show (b.1+p*(m : ℝ),b.2) ∈ Prod.fst ⁻¹' J from hq)]
      exact natCast_le_foldedFreeBandCount_of_finset S hr hS
    · rw [indicator_of_notMem hq]
      exact zero_le
  refine (lintegral_mono (fun b => ENNReal.tsum_le_tsum (hPoint b))).trans ?_
  rw [lintegral_foldedChannelSum_prod_eq hp f hf]
  let M := ENNReal.ofReal (2*K/Real.sqrt (E/(4*Fhi)))
  refine (lintegral_mono (g := J.indicator (fun _ => M)) ?_).trans_eq (lintegral_indicator_const hJ M)
  intro q
  by_cases hq : q ∈ J
  · rw [indicator_of_mem hq]
    have hEq (b : ℝ) : f (q,b) = count (q,b) :=
      indicator_of_mem (show (q,b) ∈ Prod.fst ⁻¹' J from hq) count
    simp_rw [hEq]
    exact lintegral_layeredEnergy_freeBandCount_le F B hF hB hFlo hFbounds hB0 hBmax hp hK hE
      (hBarrier q hq) hLarge
  · rw [indicator_of_notMem hq]
    have hEq (b : ℝ) : f (q,b) = 0 :=
      indicator_of_notMem (show (q,b) ∉ Prod.fst ⁻¹' J from hq) count
    simp_rw [hEq,lintegral_zero]
    exact le_rfl

/-- The actual physical rank sum over all first channels with
above-barrier momenta in `J` has expectation bounded by its unfolded
length times the one-dimensional optical rank width. -/
theorem exists_layeredEnergy_foldedPhysicalRank_on_aboveBarrier_le
    (F B : UnitAddCircle → ℝ) (hF : Continuous F) (hB : Continuous B)
    (hFs : ContDiff ℝ ∞ (fun z : ℝ => F (z : UnitAddCircle)))
    (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle)))
    {Bmax Flo Fhi L : ℝ} (hFlo : 0 < Flo) (hFbounds : ∀ z, Flo ≤ F z ∧ F z ≤ Fhi)
    (hBmaxPos : 0 < Bmax) (hB0 : ∀ z, 0 ≤ B z) (hBmax : ∀ z, B z ≤ Bmax) (hL : 0 ≤ L)
    (hG : ∀ i j, Continuous (fun y => layeredTransverseMatrix B 0 F y i j))
    (hGsym : ∀ y i j, layeredTransverseMatrix B 0 F y i j = layeredTransverseMatrix B 0 F y j i)
    (hG₀ : ∀ y (z : TransversePhase), 0 ≤ ∑ i, ∑ j, layeredTransverseMatrix B 0 F y i j*(z i*z j)) :
    ∃ K : ℝ, 0 < K ∧ ∀ E : ℝ, 0 < E → 4*Fhi*K ≤ E →
      ∀ (J : Set ℝ), MeasurableSet J → (∀ q ∈ J, q^2*Bmax ≤ E/2) →
      ∀ (d : ℝ), 0 ≤ d → ∀ (a : ℝ) (ha : 0 < a)
        (hell : RealElliptic (stationaryField (fun _ => d) (layeredTransverseMatrix B 0 F) 0) a),
        E+L < d*(2*Real.pi)^2 →
        let A := stationaryField (fun _ => d) (layeredTransverseMatrix B 0 F) 0
        let hA := continuous_boundedField (stationaryField_continuous (fun _ => d)
          (layeredTransverseMatrix B 0 F) 0 continuous_const hG)
        let hs := stationaryField_symmetric (fun _ => d) (layeredTransverseMatrix B 0 F) 0 hGsym
        let r (b : ℝ × ℝ) (m : ℤ) := Module.finrank ℂ (physicalChannelShell A hA a ha hell hs
          (linkedPhase ![b.1,b.2] 0 0) (E-L) (E+L) m)
        let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc 0 (2*Real.pi))).prod
          (volume.restrict (Ioc 0 (2*Real.pi)))
        (∫⁻ b : ℝ × ℝ, ∑' m : ℤ, J.indicator (fun _ => (r b m : ℝ≥0∞)) (b.1+2*Real.pi*(m : ℝ)) ∂μ) ≤
          ENNReal.ofReal (2*K/Real.sqrt (E/(4*Fhi)))*volume J := by
  obtain ⟨K,hK,hBand⟩ := exists_layeredEnergy_physicalRank_le_freeBand F B hF hB hFs hBs
    hFlo hFbounds hBmaxPos hB0 hBmax hL hG hGsym hG₀
  refine ⟨K,hK,?_⟩
  intro E hE hLarge J hJ hBarrier d hd a ha hell hhi
  let F' (z : ℝ) := F (z : UnitAddCircle)
  let B' (z : ℝ) := B (z : UnitAddCircle)
  apply lintegral_foldedRank_on_aboveBarrier_le F' B' hFs.continuous hBs.continuous
    hFlo (fun z => hFbounds _) (fun z => hB0 _) (fun z => hBmax _) (by positivity) hK.le hE hLarge
    J hJ hBarrier
  intro b m hb
  exact hBand E hE ![b.1,b.2] m (hBarrier _ hb) d hd a ha hell hhi

end PeriodicAcoustic.Class44
