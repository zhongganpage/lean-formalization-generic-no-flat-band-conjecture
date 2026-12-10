import PeriodicAcoustic.Class41CircleGaugedRestriction
import PeriodicAcoustic.Class41CutCircleBracketing

/-! Local Fourier observations of a gauged circle vector give a kinetic
floor on an interval with zero endpoint traces. -/

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Interval InnerProductSpace

namespace PeriodicAcoustic.Class41

local instance cutOnePositive : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private def cutGaugeTest (T β : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  fourier (-n) (t : AddCircle T) * circleLocalGauge β t

private theorem cutGaugeTest_continuous (T β : ℝ) (n : ℤ) :
    Continuous (cutGaugeTest T β n) :=
  ((map_continuous (fourier (-n))).comp (AddCircle.continuous_mk' T)).mul (circleLocalGauge_continuous β)

private theorem cutGaugeTest_norm (T β : ℝ) (n : ℤ) (t : ℝ) :
    ‖cutGaugeTest T β n t‖ ≤ 1 := by
  simp only [cutGaugeTest, norm_mul, circleLocalGauge_norm, mul_one, fourier_apply, Circle.norm_coe, le_refl]

/-- The local normalized Fourier coefficient of the gauged value is
a linear observation of the global vector. -/
def cutCircleObserve (a T β : ℝ) (n : ℤ) : CircleFourierL2 →L[ℂ] ℂ :=
  ((1 / T : ℝ) : ℂ) • circleFourier_segmentIntegralCLM a (a+T) (cutGaugeTest T β n)
    (cutGaugeTest_continuous T β n) (cutGaugeTest_norm T β n)

theorem cutCircleObserve_eq_fourierCoeff {T : ℝ} [hT : Fact (0 < T)]
    (a β : ℝ) (ha : 0 ≤ a) (hEnd : a+T ≤ 1)
    (F : C(AddCircle (1 : ℝ),ℂ)) (n : ℤ) :
    cutCircleObserve a T β n (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ F) =
      fourierCoeff (AddCircle.liftIoc T a
        (fun t : ℝ => circleLocalGauge β t * F (t : AddCircle (1 : ℝ)))) n := by
  have hac : a ≤ a+T := le_add_of_nonneg_right hT.out.le
  rw [cutCircleObserve, smul_apply, smul_eq_mul, circleFourier_segmentIntegralCLM_apply_continuous
      _ _ _ _ _ ha hEnd hac, fourierCoeff_eq_intervalIntegral _ _ a]
  simp only [Complex.real_smul, smul_eq_mul]
  congr 1
  apply intervalIntegral.integral_congr_ae
  rw [uIoc_of_le hac]
  apply Eventually.of_forall
  intro t ht
  rw [AddCircle.liftIoc_coe_apply ht, cutGaugeTest, mul_assoc]

private theorem continuous_circle_toLp_eq_ae_on_interval {a c : ℝ} (ha : 0 ≤ a) (hc : c ≤ 1)
    (F : C(AddCircle (1 : ℝ),ℂ)) :
    Filter.Eventually (fun t : ℝ => (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ F)
      (t : AddCircle (1 : ℝ)) = F (t : AddCircle (1 : ℝ)))
      (ae ((volume : Measure ℝ).restrict (Ioc a c))) := by
  have h : MeasurePreserving (fun t : ℝ => (t : AddCircle (1 : ℝ)))
      (volume.restrict (Ioc 0 1)) (@AddCircle.haarAddCircle 1 cutOnePositive) := by
    simpa only [zero_add, AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
      using AddCircle.measurePreserving_mk (1 : ℝ) 0
  exact ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc ha hc)
    (h.quasiMeasurePreserving.ae (ContinuousMap.coeFn_toLp (p := 2)
      (μ := AddCircle.haarAddCircle) (𝕜 := ℂ) F))

private theorem cutCircle_scale_energy {κ T : ℝ} (hκ : 0 < κ) (hT : 0 < T) (n : ℤ) :
    ((n : ℝ) / (T / (2 * Real.pi * Real.sqrt κ)))^2 = κ * (2 * Real.pi * (n : ℝ) / T)^2 := by
  have hs := Real.sq_sqrt hκ.le
  have hsz := (Real.sqrt_pos.mpr hκ).ne'
  field_simp [hT.ne', Real.pi_ne_zero, hsz]
  rw [hs]

set_option maxHeartbeats 800000 in
/-- Vanishing observations of the low periodic comparison modes force
the closed energy floor on one cell, strictly for a nonzero local mass. -/
theorem cutCircle_energy_floor_of_observe_eq_zero {κ T : ℝ} [hT : Fact (0 < T)]
    (hκ : 0 < κ) (a β cutoff : ℝ) (ha : 0 ≤ a) (hEnd : a+T ≤ 1)
    (f g : CircleFourierL2) (F : C(AddCircle (1 : ℝ),ℂ))
    (hF : ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ F = f)
    (hC : ∀ n : ℤ, fourierCoeff g n = ((2*Real.pi*(n:ℝ)+β : ℝ) : ℂ)*fourierCoeff f n)
    (h₀ : F (a : AddCircle (1 : ℝ)) = 0)
    (h₁ : F ((a+T : ℝ) : AddCircle (1 : ℝ)) = 0)
    (hObs : ∀ n ∈ cutCircleModes (T / (2 * Real.pi * Real.sqrt κ)) cutoff,
      cutCircleObserve a T β n f = 0) :
    let mass := ∫ t in a..a+T, ‖f (t : AddCircle (1 : ℝ))‖^2
    let energy := κ * (∫ t in a..a+T, ‖g (t : AddCircle (1 : ℝ))‖^2)
    cutoff * mass ≤ energy ∧ (0 < mass → cutoff * mass < energy) := by
  let scale := T / (2 * Real.pi * Real.sqrt κ)
  have hs : 0 < scale := div_pos hT.out (by positivity)
  let U := AddCircle.liftIoc T a (fun t : ℝ => circleLocalGauge β t * F (t : AddCircle (1 : ℝ)))
  let V := AddCircle.liftIoc T a (fun t : ℝ => circleLocalGauge β t * g (t : AddCircle (1 : ℝ)))
  obtain ⟨hU,hV,hUV⟩ := circleFourier_restrict_gauged a β ha hEnd f g F hF hC h₀ h₁
  let Uc : C(AddCircle T,ℂ) := ⟨U,hU⟩
  let u := ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ Uc
  let v := hV.toLp V
  let c (n : ℤ) := fourierCoeff u n
  let μ : Measure (AddCircle T) := AddCircle.haarAddCircle
  have huAE : ∀ᵐ z ∂μ, u z = U z := ContinuousMap.coeFn_toLp (p := 2)
    (μ := AddCircle.haarAddCircle) (𝕜 := ℂ) Uc
  have hvAE : ∀ᵐ z ∂μ, v z = V z := hV.coeFn_toLp
  have hcoeff (n : ℤ) : fourierCoeff v n = ((2*Real.pi*(n:ℝ)/T : ℝ) : ℂ)*c n := by
    change fourierCoeff v n = _ * fourierCoeff u n
    rw [fourierCoeff_congr_ae hvAE, fourierCoeff_congr_ae huAE]
    exact hUV n
  have hZero (n : ℤ) (hn : n ∈ cutCircleModes scale cutoff) : c n = 0 := by
    change fourierCoeff u n = 0
    rw [fourierCoeff_congr_ae huAE, ← cutCircleObserve_eq_fourierCoeff a β ha hEnd F n, hF]
    exact hObs n hn
  let massLocal := ∫ t : AddCircle T, ‖u t‖^2 ∂μ
  let energyLocal := κ * ∫ t : AddCircle T, ‖v t‖^2 ∂μ
  have hM : HasSum (fun n => ‖c n‖^2) massLocal := hasSum_sq_fourierCoeff u
  have hE : HasSum (fun n : ℤ => ((n:ℝ)/scale)^2 * ‖c n‖^2) energyLocal := by
    apply ((hasSum_sq_fourierCoeff v).mul_left κ).congr_fun
    intro n
    rw [hcoeff, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      cutCircle_scale_energy hκ hT.out, mul_assoc]
  have hQa (n : ℤ) : cutoff * ‖c n‖^2 ≤ ((n:ℝ)/scale)^2 * ‖c n‖^2 := by
    by_cases hn : n ∈ cutCircleModes scale cutoff
    · simp [hZero n hn]
    · exact mul_le_mul_of_nonneg_right
        (le_of_not_ge fun H => hn ((mem_cutCircleModes_iff_div_sq hs n).mpr H)) (sq_nonneg _)
  have hLe : cutoff * massLocal ≤ energyLocal := by
    have hSum := Summable.tsum_le_tsum hQa (hM.mul_left cutoff).summable hE.summable
    rwa [(hM.mul_left cutoff).tsum_eq, hE.tsum_eq] at hSum
  have hLt (hm : 0 < massLocal) : cutoff * massLocal < energyLocal := by
    have hNZ : ∃ n, c n ≠ 0 := by
      by_contra! hn
      have hm₀ := hM.tsum_eq
      simp only [hn, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), tsum_zero] at hm₀
      linarith
    simpa only [hE.tsum_eq] using
      cutCircle_energy_gt_of_low_coeff_zero hs c hM hE.summable hNZ hZero
  have hMass : T * massLocal = ∫ t in a..a+T, ‖f (t : AddCircle (1 : ℝ))‖^2 := by
    have huInt : massLocal = ∫ z : AddCircle T, ‖U z‖^2 ∂μ :=
      integral_congr_ae (huAE.mono fun _ h => congrArg (fun z : ℂ => ‖z‖^2) h)
    rw [huInt, circleGaugedLift_mass a β]
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le (le_add_of_nonneg_right hT.out.le)]
    have hval := continuous_circle_toLp_eq_ae_on_interval ha hEnd F
    rw [hF] at hval
    exact hval.mono fun _ ht => congrArg (fun z : ℂ => ‖z‖^2) ht.symm
  have hKinetic : T * energyLocal = κ * (∫ t in a..a+T, ‖g (t : AddCircle (1 : ℝ))‖^2) := by
    have hvInt : (∫ z : AddCircle T, ‖v z‖^2 ∂μ) = ∫ z : AddCircle T, ‖V z‖^2 ∂μ :=
      integral_congr_ae (hvAE.mono fun _ h => congrArg (fun z : ℂ => ‖z‖^2) h)
    rw [show energyLocal = κ * (∫ z : AddCircle T, ‖v z‖^2 ∂μ) from rfl, hvInt, mul_left_comm,
      circleGaugedLift_mass a β]
  dsimp only
  rw [← hMass, ← hKinetic, mul_left_comm]
  exact ⟨mul_le_mul_of_nonneg_left hLe hT.out.le, fun hp =>
    mul_lt_mul_of_pos_left (hLt (pos_of_mul_pos_right hp hT.out.le)) hT.out⟩


end PeriodicAcoustic.Class41
