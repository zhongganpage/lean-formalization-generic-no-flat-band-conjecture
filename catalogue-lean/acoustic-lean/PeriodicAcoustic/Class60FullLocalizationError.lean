import PeriodicAcoustic.Class60FullAxialLocalization
import PeriodicAcoustic.Class60FourierMassBound

/-! The full Fourier localization error has the source's uniform
`1 / N` bound in physical mass. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class60

attribute [local instance] circleHaarMeasureSpace

theorem stationarySignedFourierEntry_of_sameSign (A : TrigTensor) (a θ : ℝ)
    (hθ : 0 < θ) (n m : Index) (h : axialMomentumSign a (n 0) = axialMomentumSign a (m 0)) :
    stationarySignedFourierEntry A a θ n m =
      ((|axialMomentum a (n 0)| + |axialMomentum a (m 0)| : ℝ) : ℂ) * A.coefficient (n - m) 0 0 := by
  let B : ℤ → ℂ →L[ℂ] ℂ := fun _ => A.coefficient (n - m) 0 0 • ContinuousLinearMap.id ℂ ℂ
  have hB := congrArg (fun T : ℂ →L[ℂ] ℂ => T 1)
    (dividedSignedAxialEntry_of_same_sign hθ B (n 0) (m 0) h)
  simpa only [B, dividedSignedAxialEntry, stationarySignedFourierEntry, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, mul_one] using hB

def fullLocalizationEntryCap (A : TrigTensor) (a N : ℝ) : ℝ :=
  (stationaryAxialCoefficientCap A * (1 + 2 * |a|)) *
    (5 + stationaryAxialBand A) * Real.pi ^ 2 * stationaryAxialBand A ^ 2 / (8 * N)

private theorem fullLocalizationEntryCap_nonneg (A : TrigTensor) (a : ℝ) {N : ℝ} (hN : 0 < N) :
    0 ≤ fullLocalizationEntryCap A a N := by
  unfold fullLocalizationEntryCap stationaryAxialCoefficientCap stationaryAxialBand
  positivity

theorem stationaryLocalization_entry_bound (A : TrigTensor) (a θ N : ℝ) (hθ : 0 < θ)
    (hN : 1 ≤ N) (ha : stationaryAxialBand A + |a| ≤ N) (n g : Index)
    (hg : g ∈ stationaryShifts A) :
    axialCutoffDefect N (n 0 : ℝ) ((n - g) 0 : ℝ) *
      ‖stationarySignedFourierEntry A a θ n (n - g)‖ ≤ fullLocalizationEntryCap A a N := by
  let W := stationaryAxialBand A
  let M := stationaryAxialCoefficientCap A
  let c := M * (1 + 2 * |a|)
  let m := n - g
  let z := stationarySignedFourierEntry A a θ n m
  let B : ℤ → ℤ → ℂ →L[ℂ] ℂ := fun _ _ => z • ContinuousLinearMap.id ℂ ℂ
  have hW : 0 ≤ W := by unfold W stationaryAxialBand; positivity
  have hM : 0 ≤ M := by unfold M stationaryAxialCoefficientCap; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  have hhop : |(n 0 : ℝ) - (m 0 : ℝ)| ≤ W := by
    have hb : |(g 0 : ℝ)| ≤ W := Finset.single_le_sum (fun q _ => abs_nonneg (q 0 : ℝ)) hg
    simpa only [m, Pi.sub_apply, Int.cast_sub, sub_sub_cancel] using hb
  have hC : ‖A.coefficient (n - m) 0 0‖ ≤ M := by
    have hb : ‖A.coefficient g 0 0‖ ≤ M :=
      Finset.single_le_sum (fun q _ => norm_nonneg (A.coefficient q 0 0)) hg
    simpa only [m, sub_sub_cancel] using hb
  have hb : ‖B (n 0) (m 0)‖ = ‖z‖ := by
    simp only [B, norm_smul, ContinuousLinearMap.norm_id, mul_one]
  have hbound := axialLocalizationError_norm_le hN hW hc B (n 0) (m 0) hhop
    (fun hout => by
      rw [hb]
      have hs := axialMomentumSign_eq_of_band_of_outer ha hhop hout
      have hsize : |axialMomentum a (n 0)| + |axialMomentum a (m 0)| ≤
          (1 + 2 * |a|) * (1 + |(n 0 : ℝ)| + |(m 0 : ℝ)|) := by
        unfold axialMomentum
        nlinarith only [abs_add_le (n 0 : ℝ) a, abs_add_le (m 0 : ℝ) a,
          mul_nonneg (abs_nonneg a) (abs_nonneg (n 0 : ℝ)),
          mul_nonneg (abs_nonneg a) (abs_nonneg (m 0 : ℝ))]
      dsimp only [z]
      rw [stationarySignedFourierEntry_of_sameSign A a θ hθ n m hs, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
      refine (mul_le_mul hsize hC (norm_nonneg _) (by positivity)).trans_eq ?_
      dsimp only [c]
      ring)
  simpa only [axialLocalizationError, norm_smul, hb, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (axialCutoffDefect_nonneg _ _ _), fullLocalizationEntryCap, c, W, M] using hbound

/-- The total full-domain defect has an explicit phase-independent
Schur constant times the physical mass. -/
theorem stationaryFourierLocalizationError_abs_le (A : TrigTensor) (a θ N : ℝ)
    (hθ : 0 < θ) (hN : 1 ≤ N) (ha : stationaryAxialBand A + |a| ≤ N) (u : formGraph 0) :
    |stationaryFourierLocalizationError A a θ N (mFourierCoeff (formGraphValue 0 u))| ≤
      (stationaryShifts A).card * fullLocalizationEntryCap A a N * ‖formGraphValue 0 u‖ ^ 2 := by
  let f := mFourierCoeff (formGraphValue 0 u)
  let K := fullLocalizationEntryCap A a N
  have hK : 0 ≤ K := fullLocalizationEntryCap_nonneg A a (zero_lt_one.trans_le hN)
  let D (n g : Index) := (axialCutoffDefect N (n 0 : ℝ) ((n - g) 0 : ℝ) : ℂ) *
    stationarySignedFourierEntry A a θ n (n - g)
  have hD (g : Index) (hg : g ∈ stationaryShifts A) (n : Index) : ‖D n g‖ ≤ K := by
    simp only [D, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (axialCutoffDefect_nonneg _ _ _)]
    exact stationaryLocalization_entry_bound A a θ N hθ hN ha n g hg
  have hEq : stationaryFourierLocalizationError A a θ N f =
      finiteHopFourierForm (stationaryShifts A) D f f := by
    apply Finset.sum_congr rfl
    intro g _
    apply tsum_congr
    intro n
    let z := axialCutoffDefect N (n 0 : ℝ) ((n - g) 0 : ℝ)
    let v := stationarySignedFourierEntry A a θ n (n - g)
    change z * (conj (f n) * v * f (n - g)).re =
      (conj (f n) * ((z : ℂ) * v) * f (n - g)).re
    rw [show conj (f n) * ((z : ℂ) * v) * f (n - g) =
      (z : ℂ) * (conj (f n) * v * f (n - g)) by ring]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hf : Summable fun n : Index => ‖f n‖ ^ 2 := (hasSum_sq_mFourierCoeff _).summable
  have h := finiteHopFourierForm_abs_le (stationaryShifts A) D f f hf hf hK
    (t := 1) zero_lt_one hD
  rw [← hEq, show fourierSquareMass f = ‖formGraphValue 0 u‖ ^ 2 from fourierSquareMass_coeff _] at h
  convert h using 1
  ring

end PeriodicAcoustic.Class60
