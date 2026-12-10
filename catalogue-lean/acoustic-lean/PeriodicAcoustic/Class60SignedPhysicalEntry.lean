import PeriodicAcoustic.Class60ShellLineForm

/-! The exact normalized sign pairing of the complex physical rows. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class60

theorem stationarySignedFourierEntry_eq_pair (A : TrigTensor) (a θ : ℝ) (hθ : θ ≠ 0)
    (n m : Index) :
    stationarySignedFourierEntry A a θ n m =
      ((axialMomentumSign a (n 0) : ℂ) * normalizedStationaryAxialEntry A a θ n m -
        (axialMomentumSign a (m 0) : ℂ) * conj (normalizedStationaryAxialEntry A a θ m n)) /
        (2 * Complex.I * (θ : ℂ)) := by
  have h : m - n = -(n - m) := by abel
  unfold stationarySignedFourierEntry Class48.signedRowFactor normalizedStationaryAxialEntry
  rw [h, A.coefficient_neg]
  simp only [normalizedAxialComplexMomentum, axialMomentum, map_mul, Complex.conj_conj]
  have hθc : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ
  field_simp [Complex.I_ne_zero, hθc]

def stationarySignedRawPair (A : TrigTensor) (a θ : ℝ) (u : Index → ℂ) (n m : Index) : ℂ :=
  (axialMomentumSign a (n 0) : ℂ) * conj (u n) *
    normalizedStationaryAxialEntry A a θ n m * u m

theorem stationarySignedFourierEntry_pairing_eq (A : TrigTensor) (a θ : ℝ) (hθ : θ ≠ 0)
    (u : Index → ℂ) (n m : Index) :
    conj (u n) * stationarySignedFourierEntry A a θ n m * u m =
      (stationarySignedRawPair A a θ u n m - conj (stationarySignedRawPair A a θ u m n)) /
        (2 * Complex.I * (θ : ℂ)) := by
  simp only [stationarySignedFourierEntry_eq_pair A a θ hθ, stationarySignedRawPair, map_mul,
    Complex.conj_ofReal, Complex.conj_conj]
  have hθc : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ
  field_simp [Complex.I_ne_zero, hθc]

theorem stationarySignedFourierEntry_re_pairing_eq (A : TrigTensor) (a θ : ℝ) (hθ : θ ≠ 0)
    (u : Index → ℂ) (n m : Index) :
    (conj (u n) * stationarySignedFourierEntry A a θ n m * u m).re =
      ((stationarySignedRawPair A a θ u n m).im + (stationarySignedRawPair A a θ u m n).im) /
        (2 * θ) := by
  rw [stationarySignedFourierEntry_pairing_eq A a θ hθ, Complex.div_re, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im,
    Complex.re_ofNat, Complex.im_ofNat]
  field_simp
  ring

/-- The finite signed form is exactly the divided imaginary part of the
physical row pairing with the axial sign. -/
theorem stationarySignedFiniteForm_eq_dividedImag (A : TrigTensor) (a θ : ℝ) (hθ : θ ≠ 0)
    (F : Finset Index) (u : Index → ℂ) :
    stationarySignedFiniteForm A a θ F u =
      (∑ n ∈ F, ∑ m ∈ F, stationarySignedRawPair A a θ u n m).im / θ := by
  unfold stationarySignedFiniteForm
  simp only [stationarySignedFourierEntry_re_pairing_eq A a θ hθ, Complex.im_sum]
  simp only [add_div, Finset.sum_add_distrib, ← Finset.sum_div]
  rw [Finset.sum_comm (f := fun n m => (stationarySignedRawPair A a θ u m n).im)]
  ring

end PeriodicAcoustic.Class60
