import PeriodicAcoustic.Class60SignedPhysicalEntry

/-! Absolute convergence of the full signed form at any physical form
vector and exact vanishing on a stationary weak-kernel vector. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class60

attribute [local instance] circleHaarMeasureSpace

private theorem shiftedMomentumCoeff_summable_sq (a θ : ℝ) (u : formGraph 0) :
    Summable fun n : Index =>
      ‖normalizedAxialComplexMomentum a θ (n 0) * mFourierCoeff (formGraphValue 0 u) n‖ ^ 2 := by
  let p : ℂ := (2 * Real.pi : ℝ)
  let v : CellL2 := p⁻¹ • formGraphGrad 0 0 u +
    ((a : ℂ) + (θ : ℂ) * Complex.I) • formGraphValue 0 u
  have hp : p ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have h (n : Index) : mFourierCoeff v n =
      normalizedAxialComplexMomentum a θ (n 0) * mFourierCoeff (formGraphValue 0 u) n := by
    have hg := (mem_formGraph 0 _).mp u.property 0 n
    change mFourierCoeff (formGraphGrad 0 0 u) n =
      (momentum 0 n 0 : ℂ) * mFourierCoeff (formGraphValue 0 u) n at hg
    rw [← coefficientCLM_apply]
    simp only [v, map_add, map_smul, coefficientCLM_apply, smul_eq_mul, hg, momentum,
      Pi.zero_apply, add_zero, normalizedAxialComplexMomentum, Complex.ofReal_add]
    have hmul : (↑(2 * Real.pi * (n 0 : ℝ)) : ℂ) = p * (n 0 : ℝ) := by
      simp only [p, Complex.ofReal_mul]
    have hcancel : p⁻¹ * (p * (n 0 : ℝ)) = (n 0 : ℝ) := by
      rw [← mul_assoc, inv_mul_cancel₀ hp, one_mul]
    rw [hmul, ← mul_assoc p⁻¹ (p * (n 0 : ℝ)), hcancel]
    ring
  simpa only [h] using (hasSum_sq_mFourierCoeff v).summable

private theorem axialMomentumSign_abs (a : ℝ) (n : ℤ) : |axialMomentumSign a n| = 1 := by
  unfold axialMomentumSign
  split <;> norm_num

theorem stationarySignedRawPair_summable_norm (A : TrigTensor) (a θ : ℝ)
    (u : formGraph 0) (g : Index) :
    Summable fun n : Index => ‖stationarySignedRawPair A a θ
      (mFourierCoeff (formGraphValue 0 u)) n (n - g)‖ := by
  let f := mFourierCoeff (formGraphValue 0 u)
  let t (n : Index) := ‖normalizedAxialComplexMomentum a θ (n 0) * f n‖
  have ht : Summable fun n : Index => t n ^ 2 := shiftedMomentumCoeff_summable_sq a θ u
  have htg : Summable fun n : Index => t (n - g) ^ 2 :=
    ht.comp_injective (fun _ _ h => sub_left_inj.mp h)
  have hDom : Summable fun n : Index => (‖A.coefficient g 0 0‖ / 2) *
      (t n ^ 2 + t (n - g) ^ 2) := (ht.add htg).mul_left _
  apply hDom.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro n
  have hnorm : ‖stationarySignedRawPair A a θ f n (n - g)‖ =
      ‖A.coefficient g 0 0‖ * (t n * t (n - g)) := by
    simp only [stationarySignedRawPair, normalizedStationaryAxialEntry, sub_sub_cancel, t,
      norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, axialMomentumSign_abs, one_mul]
    ring
  rw [hnorm]
  calc
    _ ≤ ‖A.coefficient g 0 0‖ * ((t n ^ 2 + t (n - g) ^ 2) / 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (t n - t (n - g))]) (norm_nonneg _)
    _ = _ := by ring

private theorem stationaryShifts_neg_image (A : TrigTensor) :
    (stationaryShifts A).image Neg.neg = stationaryShifts A := by
  unfold stationaryShifts
  rw [Finset.image_insert, Finset.image_union, Finset.image_image]
  simp [Finset.union_comm]

/-- Full divided signed form, summing each finite Fourier hop over the
entire physical form-domain Fourier sequence. -/
def stationarySignedFourierForm (A : TrigTensor) (a θ : ℝ) (f : Index → ℂ) : ℝ :=
  ∑ g ∈ stationaryShifts A, ∑' n : Index,
    (conj (f n) * stationarySignedFourierEntry A a θ n (n - g) * f (n - g)).re

theorem stationarySignedFourierForm_eq_dividedImag (A : TrigTensor) (a θ : ℝ) (hθ : θ ≠ 0)
    (u : formGraph 0) :
    stationarySignedFourierForm A a θ (mFourierCoeff (formGraphValue 0 u)) =
      (∑' n : Index, ∑ g ∈ stationaryShifts A,
        (stationarySignedRawPair A a θ (mFourierCoeff (formGraphValue 0 u)) n (n - g)).im) / θ := by
  classical
  let f := mFourierCoeff (formGraphValue 0 u)
  let F (n g : Index) := (stationarySignedRawPair A a θ f n (n - g)).im
  let G (n g : Index) := (stationarySignedRawPair A a θ f (n - g) n).im
  have hF (g : Index) : Summable fun n : Index => F n g := by
    apply (stationarySignedRawPair_summable_norm A a θ u g).of_norm_bounded
    intro n
    exact Complex.abs_im_le_norm _
  have hFG (n g : Index) : G n g = F (n - g) (-g) := by
    dsimp only [G, F]
    rw [sub_neg_eq_add, sub_add_cancel]
  have hG (g : Index) : Summable fun n : Index => G n g := by
    simp only [hFG]
    exact (hF (-g)).comp_injective (fun _ _ h => sub_left_inj.mp h)
  have hShift (g : Index) :
      (∑' n : Index, G n g) = ∑' n : Index, F n (-g) := by
    simp only [hFG]
    have h := (Equiv.addRight (-g)).tsum_eq (fun n : Index => F n (-g))
    change (∑' n : Index, F (n + -g) (-g)) = _ at h
    simpa only [sub_eq_add_neg] using h
  have hSymm : (∑ g ∈ stationaryShifts A, ∑' n : Index, G n g) =
      ∑ g ∈ stationaryShifts A, ∑' n : Index, F n g := by
    simp only [hShift]
    conv_rhs => rw [← stationaryShifts_neg_image A]
    symm
    exact Finset.sum_image (fun _ _ _ _ h => neg_injective h)
  calc
    _ = ∑ g ∈ stationaryShifts A,
        ((∑' n : Index, F n g) + (∑' n : Index, G n g)) / (2 * θ) := by
      apply Finset.sum_congr rfl
      intro g _
      simp only [stationarySignedFourierEntry_re_pairing_eq A a θ hθ, F, G, f, div_eq_mul_inv,
        tsum_mul_right, (hF g).tsum_add (hG g)]
    _ = ((∑ g ∈ stationaryShifts A, ∑' n : Index, F n g) +
        (∑ g ∈ stationaryShifts A, ∑' n : Index, G n g)) / (2 * θ) := by
      rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ = (∑ g ∈ stationaryShifts A, ∑' n : Index, F n g) / θ := by
      rw [hSymm]
      ring
    _ = _ := by rw [← Summable.tsum_finsetSum (fun g _ => hF g)]

private theorem stationarySignedRawPair_im_sum_eq_zero_of_kernel (A : TrigTensor)
    (C : Fin 2 → Fin 2 → ℝ) (hC : ∀ i j, C i j = C j i) (a θ e : ℝ)
    (β : Fin 2 → ℝ) (u : formGraph 0)
    (hu : complexFormPencil (stationaryTensor A C hC).field
      (stationaryTensor A C hC).boundedField (Class56.physicalScale * e)
        (normalizedStationaryPhase a θ β) u = 0) (n : Index) :
    ∑ g ∈ stationaryShifts A,
      (stationarySignedRawPair A a θ (mFourierCoeff (formGraphValue 0 u)) n (n - g)).im = 0 := by
  let f := mFourierCoeff (formGraphValue 0 u)
  let d := stationaryTransverseEnergy C β (Fin.tail n) - e
  let s := axialMomentumSign a (n 0)
  have hrow := stationaryTensor_normalized_kernel_row A C hC a θ e β u hu n
  change (∑ m ∈ A.outgoing n, normalizedStationaryAxialEntry A a θ n m * f m) +
    (d : ℂ) * f n = 0 at hrow
  rw [← stationaryShifts_image, Finset.sum_image (fun _ _ _ _ h => sub_right_inj.mp h)] at hrow
  have he : (∑ g ∈ stationaryShifts A, stationarySignedRawPair A a θ f n (n - g)) =
      (s : ℂ) * conj (f n) * (-((d : ℂ) * f n)) := by
    calc
      _ = (s : ℂ) * conj (f n) *
          (∑ g ∈ stationaryShifts A, normalizedStationaryAxialEntry A a θ n (n - g) * f (n - g)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro g _
        unfold stationarySignedRawPair
        dsimp only [s]
        ring
      _ = _ := congrArg ((s : ℂ) * conj (f n) * ·) (eq_neg_of_add_eq_zero_left hrow)
  rw [← Complex.im_sum, he]
  have hr : (s : ℂ) * conj (f n) * (-((d : ℂ) * f n)) =
      (((-s * d) * ‖f n‖ ^ 2 : ℝ) : ℂ) := by
    rw [show (s : ℂ) * conj (f n) * (-((d : ℂ) * f n)) =
      ((-s * d : ℝ) : ℂ) * (f n * conj (f n)) by push_cast; ring,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul]
  rw [hr, Complex.ofReal_im]

/-- No finite-support assumption is needed for the divided signed form
of a physical weak-kernel vector to vanish. -/
theorem stationarySignedFourierForm_eq_zero_of_kernel (A : TrigTensor)
    (C : Fin 2 → Fin 2 → ℝ) (hC : ∀ i j, C i j = C j i) (a θ e : ℝ)
    (hθ : θ ≠ 0) (β : Fin 2 → ℝ) (u : formGraph 0)
    (hu : complexFormPencil (stationaryTensor A C hC).field
      (stationaryTensor A C hC).boundedField (Class56.physicalScale * e)
        (normalizedStationaryPhase a θ β) u = 0) :
    stationarySignedFourierForm A a θ (mFourierCoeff (formGraphValue 0 u)) = 0 := by
  rw [stationarySignedFourierForm_eq_dividedImag A a θ hθ u]
  simp_rw [stationarySignedRawPair_im_sum_eq_zero_of_kernel A C hC a θ e β u hu, tsum_zero, zero_div]

end PeriodicAcoustic.Class60
