import PeriodicAcoustic.Class60FarAxial
import PeriodicAcoustic.Class60FullLocalizationError
import PeriodicAcoustic.Class60MaterialConvolution
import PeriodicAcoustic.Class60AxialMaskMass

/-! The far part of the full signed form is coercive by the positive
physical material convolution. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class60

attribute [local instance] circleHaarMeasureSpace

private theorem momentumWeight_sq_summable (a : ℝ) (u : formGraph 0) :
    Summable fun n : Index =>
      |axialMomentum a (n 0)| ^ 2 * ‖mFourierCoeff (formGraphValue 0 u) n‖ ^ 2 := by
  let J := constantTensor (fun _ _ => 1) (fun _ _ => rfl)
  have h := stationarySignedRawPair_summable_norm J a 0 u 0
  apply h.congr
  intro n
  have hs : ‖(axialMomentumSign a (n 0) : ℂ)‖ = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, axialMomentumSign]
    split <;> norm_num
  simp only [stationarySignedRawPair, sub_zero, norm_mul, Complex.norm_conj, hs, one_mul,
    normalizedStationaryAxialEntry, sub_self, TrigTensor.coefficient, ite_true, J, constantTensor,
    Complex.ofReal_one, mul_one, Finset.sum_empty, add_zero, Complex.ofReal_zero, zero_mul,
    normalizedAxialComplexMomentum, Complex.norm_real, Real.norm_eq_abs, axialMomentum]
  ring

private theorem abs_momentumWeight_sub_le (a : ℝ) (n m : Index) :
    abs (|axialMomentum a (n 0)| - |axialMomentum a (m 0)|) ≤ |(n 0 : ℝ) - (m 0 : ℝ)| := by
  have hu := abs_add_le (axialMomentum a (n 0) - axialMomentum a (m 0)) (axialMomentum a (m 0))
  have hv := abs_add_le (axialMomentum a (m 0) - axialMomentum a (n 0)) (axialMomentum a (n 0))
  have he : axialMomentum a (n 0) - axialMomentum a (m 0) = (n 0 : ℝ) - (m 0 : ℝ) := by
    unfold axialMomentum
    ring
  rw [sub_add_cancel, he] at hu
  rw [sub_add_cancel, abs_sub_comm, he] at hv
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Full-domain far-row coercivity with the explicit `O(1/N)` loss. -/
theorem stationarySignedFourierForm_far_lower (A : TrigTensor) (a θ N c : ℝ)
    (hθ : 0 < θ) (hN : |a| < N) (ha : stationaryAxialBand A + |a| ≤ N)
    (hc : 0 ≤ c) (hmat : ∀ x, c ≤ A.field x 0 0) (u : formGraph 0) :
    let y := axialFourierMask (axialCutoffHigh N) (mFourierCoeff (formGraphValue 0 u))
    ((2 * c * (N - |a|)) - (stationaryShifts A).card *
      (stationaryAxialCoefficientCap A * stationaryAxialBand A ^ 2 / (4 * (N - |a|)))) *
      fourierSquareMass y ≤ stationarySignedFourierForm A a θ y := by
  let f := mFourierCoeff (formGraphValue 0 u)
  let y := axialFourierMask (axialCutoffHigh N) f
  let p (n : Index) := |axialMomentum a (n 0)|
  let w (n : Index) := (Real.sqrt (p n) : ℂ) * y n
  let W := stationaryAxialBand A
  let M := stationaryAxialCoefficientCap A
  let L := N - |a|
  let K := M * W ^ 2 / (4 * L)
  let S := stationaryShifts A
  let R (n g : Index) : ℂ :=
    if N < |(n 0 : ℝ)| ∧ N < |((n - g) 0 : ℝ)| then
      (((Real.sqrt (p n) - Real.sqrt (p (n - g))) ^ 2 : ℝ) : ℂ) * A.coefficient g 0 0
    else 0
  have hL : 0 < L := sub_pos.mpr hN
  have hNpos : 0 < N := (abs_nonneg a).trans_lt hN
  have hK : 0 ≤ K := by unfold K M stationaryAxialCoefficientCap; positivity
  have hf : Summable fun n : Index => ‖f n‖ ^ 2 := (hasSum_sq_mFourierCoeff _).summable
  have hy : Summable fun n : Index => ‖y n‖ ^ 2 :=
    axialFourierMask_summable_sq (axialCutoffHigh N) (fun _ => Real.abs_sin_le_one _) hf
  have hynorm (n : Index) : ‖y n‖ ≤ ‖f n‖ :=
    axialFourierMask_norm_le (axialCutoffHigh N) (fun _ => Real.abs_sin_le_one _) f n
  have hnorm (n : Index) : ‖w n‖ ^ 2 = p n * ‖y n‖ ^ 2 := by
    simp only [w, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (abs_nonneg _), p]
  have hw : Summable fun n : Index => ‖w n‖ ^ 2 := by
    have hsum : Summable fun n : Index => (p n ^ 2 * ‖f n‖ ^ 2 + ‖f n‖ ^ 2) / 2 :=
      ((momentumWeight_sq_summable a u).add hf).div_const _
    apply hsum.of_nonneg_of_le (fun _ => sq_nonneg _)
    intro n
    rw [hnorm]
    calc
      _ ≤ p n * ‖f n‖ ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hynorm n) 2) (abs_nonneg _)
      _ ≤ ((p n ^ 2 + 1) / 2) * ‖f n‖ ^ 2 := mul_le_mul_of_nonneg_right
        (by nlinarith only [sq_nonneg (p n - 1)]) (sq_nonneg _)
      _ = _ := by ring
  have hp (n : Index) (hn : N < |(n 0 : ℝ)|) : L ≤ p n := by
    have h : |(n 0 : ℝ)| ≤ p n + |a| := by
      simpa only [p, axialMomentum, add_neg_cancel_right, abs_neg]
        using abs_add_le (axialMomentum a (n 0)) (-a)
    dsimp only [L]
    linarith only [h, hn]
  have hm : L * fourierSquareMass y ≤ fourierSquareMass w := by
    unfold fourierSquareMass
    rw [← tsum_mul_left]
    apply (hy.mul_left L).tsum_le_tsum _ hw
    intro n
    by_cases hn : N < |(n 0 : ℝ)|
    · rw [hnorm]
      exact mul_le_mul_of_nonneg_right (hp n hn) (sq_nonneg _)
    · rw [show y n = 0 from axialFourierMask_high_eq_zero_of_inner hNpos f n (le_of_not_gt hn),
        norm_zero]
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using (sq_nonneg ‖w n‖)
  have hgap (n g : Index) (hg : g ∈ S) : |(n 0 : ℝ) - ((n - g) 0 : ℝ)| ≤ W := by
    have h : |(g 0 : ℝ)| ≤ W := Finset.single_le_sum (fun q _ => abs_nonneg (q 0 : ℝ)) hg
    simpa only [Pi.sub_apply, Int.cast_sub, sub_sub_cancel] using h
  have hR (g : Index) (hg : g ∈ S) (n : Index) : ‖R n g‖ ≤ K := by
    by_cases hh : N < |(n 0 : ℝ)| ∧ N < |((n - g) 0 : ℝ)|
    · have hb : ‖A.coefficient g 0 0‖ ≤ M :=
        Finset.single_le_sum (fun q _ => norm_nonneg (A.coefficient q 0 0)) hg
      have h := sqrt_sub_sq_le_of_axial_band hL (hp n hh.1) (hp (n - g) hh.2)
        ((abs_momentumWeight_sub_le a n (n - g)).trans (hgap n g hg))
      simp only [R, ite_eq_left hh, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg (Real.sqrt (p n) - Real.sqrt (p (n - g))))]
      calc
        _ ≤ W ^ 2 / (4 * L) * M := mul_le_mul h hb (norm_nonneg _) (by positivity)
        _ = K := by dsimp only [K]; ring
    · simpa only [R, ite_eq_right hh, norm_zero] using hK
  have hterm (n g : Index) (hg : g ∈ S) :
      stationarySignedFourierTerm A a θ y n g =
        2 * (conj (w n) * A.coefficient g 0 0 * w (n - g)).re +
        (conj (y n) * R n g * y (n - g)).re := by
    by_cases hh : N < |(n 0 : ℝ)| ∧ N < |((n - g) 0 : ℝ)|
    · have hSign := axialMomentumSign_eq_of_band_of_outer ha (hgap n g hg) (Or.inl hh.1)
      unfold stationarySignedFourierTerm
      rw [stationarySignedFourierEntry_of_sameSign A a θ hθ n (n - g) hSign, sub_sub_cancel]
      change (conj (y n) * (((p n + p (n - g) : ℝ) : ℂ) * A.coefficient g 0 0) * y (n - g)).re = _
      have he : conj (y n) * (((p n + p (n - g) : ℝ) : ℂ) * A.coefficient g 0 0) * y (n - g) =
          2 * (conj (w n) * A.coefficient g 0 0 * w (n - g)) +
            conj (y n) * R n g * y (n - g) := by
        rw [axial_anticommutator_geometric_identity (abs_nonneg _) (abs_nonneg _)]
        simp only [R, ite_eq_left hh, w, map_mul, Complex.conj_ofReal, Complex.ofReal_add,
          Complex.ofReal_mul, Complex.ofReal_ofNat]
        ring
      have htwo (z : ℂ) : ((2 : ℂ) * z).re = 2 * z.re := by simp [Complex.mul_re]
      rw [he, Complex.add_re, htwo]
    · rcases not_and_or.mp hh with hn | hm
      · have h : y n = 0 := axialFourierMask_high_eq_zero_of_inner hNpos f n (le_of_not_gt hn)
        simp only [stationarySignedFourierTerm, w, h, mul_zero, map_zero, zero_mul,
          Complex.zero_re, add_zero]
      · have h : y (n - g) = 0 := axialFourierMask_high_eq_zero_of_inner hNpos f (n - g)
          (le_of_not_gt hm)
        simp only [stationarySignedFourierTerm, w, h, mul_zero, Complex.zero_re, add_zero]
  have hsplit : stationarySignedFourierForm A a θ y =
      2 * stationaryMaterialFourierForm A w + finiteHopFourierForm S R y y := by
    unfold stationarySignedFourierForm stationaryMaterialFourierForm finiteHopFourierForm
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro g hg
    have hwg : Summable fun n : Index => (conj (w n) * A.coefficient g 0 0 * w (n - g)).re :=
      (finiteHopFourierTerm_summable_norm (fun _ q => A.coefficient q 0 0) w w hw hw g
        (fun _ => le_rfl)).of_norm
    have hyg : Summable fun n : Index => (conj (y n) * R n g * y (n - g)).re :=
      (finiteHopFourierTerm_summable_norm R y y hy hy g (hR g hg)).of_norm
    rw [← tsum_mul_left, ← (hwg.mul_left 2).tsum_add hyg]
    exact tsum_congr fun n => hterm n g hg
  have hPos : c * (L * fourierSquareMass y) ≤ stationaryMaterialFourierForm A w :=
    (mul_le_mul_of_nonneg_left hm hc).trans (stationaryMaterialFourierForm_lower_of_summable A c hmat w hw)
  have hErr := finiteHopFourierForm_abs_le S R y y hy hy hK (t := 1) zero_lt_one hR
  have hNeg := (neg_le_abs (finiteHopFourierForm S R y y)).trans hErr
  change (2 * c * L - (S.card : ℝ) * K) * fourierSquareMass y ≤ _
  rw [hsplit]
  norm_num at hNeg
  nlinarith only [hPos, hNeg]

end PeriodicAcoustic.Class60
