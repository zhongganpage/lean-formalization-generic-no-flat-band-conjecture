import PeriodicAcoustic.Class44LowEnergyRankLayered

/-! Measurable low-energy shell-rank majorants for the phase averaging. -/

noncomputable section

open MeasureTheory Module Set UnitAddTorus
open scoped BigOperators ContDiff ENNReal

namespace PeriodicAcoustic.Class44

open Class35 Class37 Class41 Class43

attribute [local instance] circleHaarMeasureSpace

set_option maxHeartbeats 1200000 in
/-- The optical trial count dominates the actual physical channel rank.
Its restriction to the small-denominator strip has the low-energy
phase-average bound, uniformly in the axial padding. -/
theorem exists_lowEnergy_paddedChannelShell_rankEnvelope
    (B F : UnitAddCircle → ℝ) (hB : Continuous B) (hF : Continuous F)
    (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle)))
    (hFs : ContDiff ℝ ∞ (fun z : ℝ => F (z : UnitAddCircle)))
    (hFpos : ∀ z, 0 < F z)
    (hG : ∀ i j, Continuous (fun y => layeredTransverseMatrix B 0 F y i j))
    (hGsym : ∀ y i j, layeredTransverseMatrix B 0 F y i j =
      layeredTransverseMatrix B 0 F y j i)
    (hG₀ : ∀ y (z : TransversePhase), 0 ≤
      ∑ i, ∑ j, layeredTransverseMatrix B 0 F y i j*(z i*z j))
    {A L D wmin W bmin bmax : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hwmin : 0 < wmin) (hW : 0 ≤ W) (hbmin : 0 < bmin) (hbmax : 0 ≤ bmax)
    (hBmin : ∀ z, bmin ≤ B z) (hBmax : ∀ z, B z ≤ bmax) :
    ∃ K ≥ 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ E w : ℝ,
      E ≤ A*(N:ℝ)^2 → wmin*N ≤ |w| → |w| ≤ W*N →
      let p := 2*Real.pi
      let J := {q : ℝ | |q+w/2| ≤ (D*(N:ℝ)^(1/5:ℝ))*Real.sqrt (E+L+1)/N}
      let μ : Measure (ℝ × ℝ) :=
        (volume.restrict (Ioc 0 p)).prod (volume.restrict (Ioc 0 p))
      ∃ M : ℤ → ℝ × ℝ → ℝ≥0∞,
        (∀ m, Measurable (M m)) ∧
        (∀ (d a : ℝ), 0 ≤ d → ∀ (ha : 0 < a)
          (hell : RealElliptic (stationaryField (fun _ => d) (layeredTransverseMatrix B 0 F) 0) a),
          E+L < d*(2*Real.pi)^2 →
          let G := layeredTransverseMatrix B 0 F
          let A₀ := stationaryField (fun _ => d) G 0
          let hA₀ := continuous_boundedField (stationaryField_continuous (fun _ => d) G 0 continuous_const hG)
          let hs := stationaryField_symmetric (fun _ => d) G 0 hGsym
          ∀ (z : ℝ × ℝ) (m : ℤ),
            (finrank ℂ (physicalChannelShell A₀ hA₀ a ha hell hs
              (linkedPhase ![z.1,z.2] 0 0) (E-L) (E+L) m) : ℝ≥0∞) ≤ M m z) ∧
        (∫⁻ z : ℝ × ℝ, ∑' m : ℤ, {z : ℝ × ℝ | z.1+p*(m:ℝ) ∈ J}.indicator
          (M m) z ∂μ) ≤ ENNReal.ofReal (K*(N:ℝ)^(2/3 : ℝ)/N) := by
  let p := 2*Real.pi
  have hp : 0 < p := by dsimp only [p]; positivity
  let F' (z : ℝ) := F (z : UnitAddCircle)
  let B' (z : ℝ) := B (z : UnitAddCircle)
  let per (V : UnitAddCircle → ℝ) : Function.Periodic (fun z : ℝ => V (z : UnitAddCircle)) 1 :=
    fun z => by simp only [AddCircle.coe_add,AddCircle.coe_period,add_zero]
  let S := layeredLowOpticalScale F'
  have hS : 0 < S := layeredLowOpticalScale_pos F' hFs.continuous (fun z => hFpos z)
  let V := layeredLowCircleCorrection F' hFs (per F) (fun z => hFpos z)
  let U := layeredLowCircleB F' B' hFs (per F) (fun z => hFpos z)
  let hV := layeredLowCircleCorrection_continuous F' hFs (per F) (fun z => hFpos z)
  let hU := layeredLowCircleB_continuous F' B' hFs hBs (per F) (per B) (fun z => hFpos z)
  have hVs := layeredLowCircleCorrection_smooth_lift F' hFs (per F) (fun z => hFpos z)
  have hUs := layeredLowCircleB_smooth_lift F' B' hFs hBs (per F) (per B) (fun z => hFpos z)
  have hUBounds := layeredLowCircleB_bounds F' B' hFs (per F) (per B) (fun z => hFpos z)
    (fun z : ℝ => ⟨hBmin z,hBmax z⟩)
  obtain ⟨K,hK,N₀,hN₀,hAvg⟩ := exists_lowEnergy_shiftedCircle_rankAverage_bound
    1 S zero_lt_one hS V U hV hU hVs hUs hA hL hD hwmin hW (mul_pos hS hbmin)
      (mul_nonneg hS.le hbmax) (fun z => (hUBounds z).1) (fun z => (hUBounds z).2) hp
  refine ⟨K,hK,N₀,hN₀,?_⟩
  intro N hN E w hE hlo hhi
  let J := {q : ℝ | |q+w/2| ≤ (D*(N:ℝ)^(1/5:ℝ))*Real.sqrt (E+L+1)/N}
  let r := shiftedCircleStrictWindowTrialRank 1 (S*E-(S*L+1)) (S*E+(S*L+1)) V U hV hU
  let M (m : ℤ) (z : ℝ × ℝ) : ℝ≥0∞ := (r (z.1+p*(m:ℝ),z.2) : ℝ≥0∞)
  have hr : Measurable r :=
    measurable_shiftedCircleStrictWindowTrialRank zero_lt_one _ _ V U hV hU
  have hM (m : ℤ) : Measurable (M m) :=
    measurable_from_nat.comp (hr.comp ((measurable_fst.add measurable_const).prodMk measurable_snd))
  refine ⟨M,hM,?_,?_⟩
  · intro d a hd ha hell hPad
    dsimp only
    intro z m
    dsimp only [M]
    norm_cast
    simpa only [r,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,add_comm z.1]
      using paddedChannelShell_finrank_le_opticalStrictWindowTrialRank
        B F hB hF hBs hFs hFpos hG hGsym hG₀ hd ha hell ![z.1,z.2] hL hPad m
  · have hApprox := hAvg N hN E w hE hlo hhi
    refine (le_of_eq (lintegral_congr (fun z => tsum_congr (fun m => ?_)))).trans hApprox
    change {z : ℝ × ℝ | z.1+p*(m:ℝ) ∈ J}.indicator (M m) z =
      {x : ℝ × ℝ | x.1 ∈ J}.indicator (fun x => (r x : ℝ≥0∞)) (z.1+p*(m:ℝ),z.2)
    by_cases hq : z.1+p*(m:ℝ) ∈ J
    · rw [indicator_of_mem (show z ∈ {z : ℝ × ℝ | z.1+p*(m:ℝ) ∈ J} from hq),
        indicator_of_mem (show (z.1+p*(m:ℝ),z.2) ∈ {x : ℝ × ℝ | x.1 ∈ J} from hq)]
    · rw [indicator_of_notMem (show z ∉ {z : ℝ × ℝ | z.1+p*(m:ℝ) ∈ J} from hq),
        indicator_of_notMem (show (z.1+p*(m:ℝ),z.2) ∉ {x : ℝ × ℝ | x.1 ∈ J} from hq)]

end PeriodicAcoustic.Class44
