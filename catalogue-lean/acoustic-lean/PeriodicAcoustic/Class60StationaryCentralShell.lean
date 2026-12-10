import PeriodicAcoustic.Class60StationaryRows

/-! Uniformly bounded physical axial rows give the sharp shell-width
decay on the axial center of a weak-kernel vector. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class60

attribute [local instance] circleHaarMeasureSpace

def stationaryShifts (A : TrigTensor) : Finset Index :=
  insert 0 (A.frequencies ∪ A.frequencies.image Neg.neg)

def stationaryAxialBand (A : TrigTensor) : ℝ :=
  ∑ g ∈ stationaryShifts A, |(g 0 : ℝ)|

def stationaryAxialCoefficientCap (A : TrigTensor) : ℝ :=
  ∑ g ∈ stationaryShifts A, ‖A.coefficient g 0 0‖

def stationaryCentralRowCap (A : TrigTensor) (a θ R : ℝ) : ℝ :=
  (R + |a| + |θ|) * stationaryAxialCoefficientCap A *
    (R + stationaryAxialBand A + |a| + |θ|)

theorem stationaryShifts_image (A : TrigTensor) (n : Index) :
    (stationaryShifts A).image (fun g => n - g) = A.outgoing n := by
  classical
  unfold stationaryShifts TrigTensor.outgoing
  rw [Finset.image_insert, Finset.image_union, Finset.image_image, sub_zero, Finset.union_comm]
  simp only [Function.comp_def, sub_eq_add_neg, neg_neg, add_comm n]

private theorem normalizedAxialComplexMomentum_norm_le (a θ : ℝ) (n : ℤ) :
    ‖normalizedAxialComplexMomentum a θ n‖ ≤ |(n : ℝ)| + |a| + |θ| := by
  unfold normalizedAxialComplexMomentum
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  exact add_le_add (abs_add_le (n : ℝ) a) (le_refl |θ|)

theorem stationaryCentralRowCap_nonneg (A : TrigTensor) (a θ : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ stationaryCentralRowCap A a θ R := by
  unfold stationaryCentralRowCap stationaryAxialBand stationaryAxialCoefficientCap
  positivity

theorem stationaryAxialEntry_norm_le_centralRowCap (A : TrigTensor) (a θ R : ℝ) (n g : Index)
    (hn : |(n 0 : ℝ)| ≤ R) (hg : g ∈ stationaryShifts A) :
    ‖normalizedStationaryAxialEntry A a θ n (n - g)‖ ≤ stationaryCentralRowCap A a θ R := by
  have hg0 : |(g 0 : ℝ)| ≤ stationaryAxialBand A :=
    Finset.single_le_sum (fun i _ => abs_nonneg (i 0 : ℝ)) hg
  have hgC : ‖A.coefficient g 0 0‖ ≤ stationaryAxialCoefficientCap A :=
    Finset.single_le_sum (fun i _ => norm_nonneg (A.coefficient i 0 0)) hg
  have hm : |((n - g) 0 : ℝ)| ≤ R + stationaryAxialBand A := by
    change |((n 0 - g 0 : ℤ) : ℝ)| ≤ _
    rw [Int.cast_sub, sub_eq_add_neg]
    exact (abs_add_le (n 0 : ℝ) (-(g 0 : ℝ))).trans
      (add_le_add hn (by simpa only [abs_neg] using hg0))
  have h₁ := (normalizedAxialComplexMomentum_norm_le a θ (n 0)).trans
    (add_le_add (add_le_add hn (le_refl |a|)) (le_refl |θ|))
  have h₂ := (normalizedAxialComplexMomentum_norm_le a θ ((n - g) 0)).trans
    (add_le_add (add_le_add hm (le_refl |a|)) (le_refl |θ|))
  rw [normalizedStationaryAxialEntry, sub_sub_cancel, norm_mul, norm_mul]
  exact mul_le_mul (mul_le_mul h₁ hgC (norm_nonneg _) ((norm_nonneg _).trans h₁)) h₂
    (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans h₁) ((norm_nonneg _).trans hgC))

set_option maxHeartbeats 1000000 in
/-- On all central axial rows, the squared physical Fourier mass outside
the real transverse shell is at most a constant times `‖u‖² / L²`. -/
theorem stationaryTensor_central_offShell_mass_le (A : TrigTensor)
    (C : Fin 2 → Fin 2 → ℝ) (hC : ∀ i j, C i j = C j i) (a θ e : ℝ)
    (β : Fin 2 → ℝ) {R L : ℝ} (hR : 0 ≤ R) (hL : 0 < L) (u : formGraph 0)
    (hu : complexFormPencil (stationaryTensor A C hC).field
      (stationaryTensor A C hC).boundedField (Class56.physicalScale * e)
        (normalizedStationaryPhase a θ β) u = 0) :
    (∑' n : Index, if |(n 0 : ℝ)| ≤ R ∧ L < |stationaryTransverseEnergy C β (Fin.tail n) - e|
      then ‖mFourierCoeff (formGraphValue 0 u) n‖ ^ 2 else 0) ≤
      (((stationaryShifts A).card : ℝ) * stationaryCentralRowCap A a θ R / L) ^ 2 *
        ‖formGraphValue 0 u‖ ^ 2 := by
  classical
  let S := stationaryShifts A
  let K := stationaryCentralRowCap A a θ R
  let f (n : Index) := mFourierCoeff (formGraphValue 0 u) n
  let k := (K / L) ^ 2 * (S.card : ℝ)
  have hK : 0 ≤ K := stationaryCentralRowCap_nonneg A a θ hR
  have hsum (n : Index) :
      (∑ m ∈ (stationaryTensor A C hC).outgoing n, normalizedStationaryAxialEntry A a θ n m * f m) =
        ∑ g ∈ S, normalizedStationaryAxialEntry A a θ n (n - g) * f (n - g) := by
    change (∑ m ∈ A.outgoing n, _) = _
    rw [← stationaryShifts_image]
    apply Finset.sum_image
    intro g _ q _ h
    exact sub_right_inj.mp h
  have hrow (n : Index) (hn : |(n 0 : ℝ)| ≤ R)
      (hdet : L < |stationaryTransverseEnergy C β (Fin.tail n) - e|) :
      ‖f n‖ ^ 2 ≤ k * ∑ g ∈ S, ‖f (n - g)‖ ^ 2 := by
    let d := stationaryTransverseEnergy C β (Fin.tail n) - e
    have h := stationaryTensor_normalized_kernel_row A C hC a θ e β u hu n
    change (∑ m ∈ (stationaryTensor A C hC).outgoing n,
      normalizedStationaryAxialEntry A a θ n m * f m) + (d : ℂ) * f n = 0 at h
    rw [hsum] at h
    have hnorm := congrArg norm (eq_neg_of_add_eq_zero_right h)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_neg] at hnorm
    have hle : L * ‖f n‖ ≤ K * ∑ g ∈ S, ‖f (n - g)‖ := by
      calc
        _ ≤ |d| * ‖f n‖ := mul_le_mul_of_nonneg_right hdet.le (norm_nonneg _)
        _ = _ := hnorm
        _ ≤ ∑ g ∈ S, ‖normalizedStationaryAxialEntry A a θ n (n - g) * f (n - g)‖ :=
          norm_sum_le _ _
        _ ≤ _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun g hg => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right
              (stationaryAxialEntry_norm_le_centralRowCap A a θ R n g hn hg) (norm_nonneg _)
    have hCS : (∑ g ∈ S, ‖f (n - g)‖) ^ 2 ≤ (S.card : ℝ) * ∑ g ∈ S, ‖f (n - g)‖ ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun g => ‖f (n - g)‖)
    have hsq := pow_le_pow_left₀ (mul_nonneg hL.le (norm_nonneg (f n))) hle 2
    rw [mul_pow, mul_pow] at hsq
    calc
      _ ≤ (K ^ 2 * ((S.card : ℝ) * ∑ g ∈ S, ‖f (n - g)‖ ^ 2)) / L ^ 2 :=
        (le_div_iff₀ (sq_pos_of_pos hL)).mpr (by
          rw [mul_comm]
          exact hsq.trans (mul_le_mul_of_nonneg_left hCS (sq_nonneg _)))
      _ = _ := by unfold k; rw [div_pow]; ring
  have hParseval : HasSum (fun n => ‖f n‖ ^ 2) (‖formGraphValue 0 u‖ ^ 2) := by
    rw [← mass_eq_norm, mass_fourierCoeff]
    exact hasSum_sq_mFourierCoeff _
  have hs (g : Index) : Summable fun n => ‖f (n - g)‖ ^ 2 :=
    hParseval.summable.comp_injective (fun _ _ h => sub_left_inj.mp h)
  have hshift (g : Index) : (∑' n : Index, ‖f (n - g)‖ ^ 2) = ‖formGraphValue 0 u‖ ^ 2 := by
    have he := (Equiv.addRight (-g)).tsum_eq (fun n : Index => ‖f n‖ ^ 2)
    change (∑' n : Index, ‖f (n + -g)‖ ^ 2) = _ at he
    simpa only [sub_eq_add_neg] using he.trans hParseval.tsum_eq
  have hdom : Summable fun n : Index => k * ∑ g ∈ S, ‖f (n - g)‖ ^ 2 :=
    (hasSum_sum (fun g _ => (hs g).hasSum)).summable.mul_left k
  let s (n : Index) :=
    if |(n 0 : ℝ)| ≤ R ∧ L < |stationaryTransverseEnergy C β (Fin.tail n) - e|
      then ‖f n‖ ^ 2 else 0
  have hp (n : Index) : s n ≤ k * ∑ g ∈ S, ‖f (n - g)‖ ^ 2 := by
    unfold s
    split
    · rename_i hn
      exact hrow n hn.1 hn.2
    · unfold k
      positivity
  have hss : Summable s := hdom.of_nonneg_of_le (fun n => by unfold s; split <;> positivity) hp
  calc
    (∑' n, s n) ≤ ∑' n : Index, k * ∑ g ∈ S, ‖f (n - g)‖ ^ 2 := hss.tsum_le_tsum hp hdom
    _ = _ := by
      rw [tsum_mul_left, Summable.tsum_finsetSum (fun g _ => hs g)]
      simp only [hshift, Finset.sum_const, nsmul_eq_mul]
      unfold k
      rw [mul_div_assoc, mul_pow]
      ring

end PeriodicAcoustic.Class60
