import PeriodicAcoustic.Class60FullSignedPairing

/-! The exact axial localization identity for the full, absolutely
convergent physical Fourier form. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class60

attribute [local instance] circleHaarMeasureSpace

def axialFourierMask (ψ : ℝ → ℝ) (u : Index → ℂ) (n : Index) : ℂ :=
  (ψ (n 0 : ℝ) : ℂ) * u n

def stationarySignedFourierTerm (A : TrigTensor) (a θ : ℝ) (f : Index → ℂ) (n g : Index) : ℝ :=
  (conj (f n) * stationarySignedFourierEntry A a θ n (n - g) * f (n - g)).re

def stationaryFourierLocalizationError (A : TrigTensor) (a θ N : ℝ) (f : Index → ℂ) : ℝ :=
  ∑ g ∈ stationaryShifts A, ∑' n : Index,
    axialCutoffDefect N (n 0 : ℝ) ((n - g) 0 : ℝ) * stationarySignedFourierTerm A a θ f n g

theorem stationarySignedFourierTerm_summable_norm (A : TrigTensor) (a θ : ℝ) (hθ : θ ≠ 0)
    (u : formGraph 0) (g : Index) :
    Summable fun n : Index =>
      ‖stationarySignedFourierTerm A a θ (mFourierCoeff (formGraphValue 0 u)) n g‖ := by
  let f := mFourierCoeff (formGraphValue 0 u)
  let D : ℂ := 2 * Complex.I * (θ : ℂ)
  let P (n : Index) := stationarySignedRawPair A a θ f n (n - g)
  let Q (n : Index) := stationarySignedRawPair A a θ f (n - g) n
  have hP : Summable fun n => ‖P n‖ := stationarySignedRawPair_summable_norm A a θ u g
  have hQ : Summable fun n => ‖Q n‖ := by
    have h : Summable fun n : Index => ‖stationarySignedRawPair A a θ f (n - g) ((n - g) - -g)‖ :=
      (stationarySignedRawPair_summable_norm A a θ u (-g)).comp_injective
        (fun _ _ he => sub_left_inj.mp he)
    simpa only [Function.comp_def, Q, f, sub_neg_eq_add, sub_add_cancel] using h
  have h : Summable fun n => (‖P n‖ + ‖Q n‖) / ‖D‖ := (hP.add hQ).div_const _
  apply h.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro n
  rw [stationarySignedFourierTerm, stationarySignedFourierEntry_pairing_eq A a θ hθ]
  change ‖((P n - conj (Q n)) / D).re‖ ≤ _
  calc
    _ ≤ ‖(P n - conj (Q n)) / D‖ := Complex.abs_re_le_norm _
    _ ≤ _ := by
      rw [norm_div]
      exact div_le_div_of_nonneg_right
        (by simpa only [Complex.norm_conj] using norm_sub_le (P n) (conj (Q n))) (norm_nonneg _)

theorem stationarySignedFourierTerm_mask (A : TrigTensor) (a θ : ℝ) (f : Index → ℂ)
    (ψ : ℝ → ℝ) (n g : Index) :
    stationarySignedFourierTerm A a θ (axialFourierMask ψ f) n g =
      (ψ (n 0 : ℝ) * ψ ((n - g) 0 : ℝ)) * stationarySignedFourierTerm A a θ f n g := by
  let x := ψ (n 0 : ℝ)
  let y := ψ ((n - g) 0 : ℝ)
  let z := stationarySignedFourierEntry A a θ n (n - g)
  have h : conj ((x : ℂ) * f n) * z * ((y : ℂ) * f (n - g)) =
      ((x * y : ℝ) : ℂ) * (conj (f n) * z * f (n - g)) := by
    simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  change (conj ((x : ℂ) * f n) * z * ((y : ℂ) * f (n - g))).re =
    (x * y) * (conj (f n) * z * f (n - g)).re
  rw [h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem stationarySignedFourierTerm_mask_summable (A : TrigTensor) (a θ : ℝ) (hθ : θ ≠ 0)
    (u : formGraph 0) (g : Index) (ψ : ℝ → ℝ) (hψ : ∀ x, |ψ x| ≤ 1) :
    Summable fun n : Index => stationarySignedFourierTerm A a θ
      (axialFourierMask ψ (mFourierCoeff (formGraphValue 0 u))) n g := by
  apply (stationarySignedFourierTerm_summable_norm A a θ hθ u g).of_norm_bounded
  intro n
  rw [stationarySignedFourierTerm_mask, norm_mul, Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (mul_le_one₀ (hψ _) (abs_nonneg _) (hψ _))

theorem stationaryFourierLocalizationError_summable (A : TrigTensor) (a θ N : ℝ) (hθ : θ ≠ 0)
    (u : formGraph 0) (g : Index) :
    Summable fun n : Index => axialCutoffDefect N (n 0 : ℝ) ((n - g) 0 : ℝ) *
      stationarySignedFourierTerm A a θ (mFourierCoeff (formGraphValue 0 u)) n g := by
  apply ((stationarySignedFourierTerm_summable_norm A a θ hθ u g).mul_left 2).of_norm_bounded
  intro n
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (axialCutoffDefect_nonneg _ _ _)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  unfold axialCutoffDefect
  linarith only [Real.neg_one_le_cos (axialCutoffAngle N (n 0 : ℝ) -
    axialCutoffAngle N ((n - g) 0 : ℝ))]

/-- On the whole physical form domain the cosine and sine masks give
an exact signed-form decomposition. -/
theorem stationarySignedFourierForm_localization (A : TrigTensor) (a θ N : ℝ) (hθ : θ ≠ 0)
    (u : formGraph 0) :
    let f := mFourierCoeff (formGraphValue 0 u)
    stationarySignedFourierForm A a θ f =
      stationarySignedFourierForm A a θ (axialFourierMask (axialCutoffLow N) f) +
      stationarySignedFourierForm A a θ (axialFourierMask (axialCutoffHigh N) f) +
      stationaryFourierLocalizationError A a θ N f := by
  let f := mFourierCoeff (formGraphValue 0 u)
  change (∑ g ∈ stationaryShifts A, ∑' n : Index, stationarySignedFourierTerm A a θ f n g) = _
  unfold stationarySignedFourierForm stationaryFourierLocalizationError
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro g _
  let F (n : Index) := stationarySignedFourierTerm A a θ
    (axialFourierMask (axialCutoffLow N) f) n g
  let G (n : Index) := stationarySignedFourierTerm A a θ
    (axialFourierMask (axialCutoffHigh N) f) n g
  let H (n : Index) := axialCutoffDefect N (n 0 : ℝ) ((n - g) 0 : ℝ) *
    stationarySignedFourierTerm A a θ f n g
  have hF : Summable F := stationarySignedFourierTerm_mask_summable A a θ hθ u g _ (fun _ =>
    Real.abs_cos_le_one _)
  have hG : Summable G := stationarySignedFourierTerm_mask_summable A a θ hθ u g _ (fun _ =>
    Real.abs_sin_le_one _)
  have hH : Summable H := stationaryFourierLocalizationError_summable A a θ N hθ u g
  change _ = (∑' n, F n) + (∑' n, G n) + ∑' n, H n
  rw [← hF.tsum_add hG, ← (hF.add hG).tsum_add hH]
  apply tsum_congr
  intro n
  dsimp only [F, G, H]
  rw [stationarySignedFourierTerm_mask, stationarySignedFourierTerm_mask,
    axialCutoffDefect_eq_sub_products]
  ring

end PeriodicAcoustic.Class60
