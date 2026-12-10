import PeriodicAcoustic.Class60AxialLocalization
import PeriodicAcoustic.Class48SignedRowFactor

/-! The Class 60 divided signed entries meet the localization hypotheses
at every noninteger normalized axial phase. -/

noncomputable section

namespace PeriodicAcoustic.Class60

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]

def axialMomentum (a : ℝ) (i : ℤ) : ℝ := (i : ℝ) + a

def axialMomentumSign (a : ℝ) (i : ℤ) : ℝ :=
  if 0 ≤ axialMomentum a i then 1 else -1

theorem axialMomentumSign_mul (a : ℝ) (i : ℤ) :
    axialMomentumSign a i * axialMomentum a i = |axialMomentum a i| := by
  by_cases hi : 0 ≤ axialMomentum a i
  · simp [axialMomentumSign, hi, abs_of_nonneg hi]
  · simp [axialMomentumSign, hi, abs_of_neg (lt_of_not_ge hi)]

/-- Opposite signs across a finite axial hop can occur only inside the
fixed radius `W + |a|`. -/
theorem axialMomentumSign_eq_of_band_of_outer {a N W : ℝ} {i j : ℤ}
    (hN : W + |a| ≤ N) (hW : |(i : ℝ) - (j : ℝ)| ≤ W)
    (hout : N < |(i : ℝ)| ∨ N < |(j : ℝ)|) :
    axialMomentumSign a i = axialMomentumSign a j := by
  have hpq : axialMomentum a i - axialMomentum a j = (i : ℝ) - (j : ℝ) := by
    simp only [axialMomentum]
    ring
  have hb (k : ℤ) : |(k : ℝ)| ≤ |axialMomentum a k| + |a| := by
    simpa only [axialMomentum, add_neg_cancel_right, abs_neg]
      using abs_add_le (axialMomentum a k) (-a)
  suffices hsame : 0 ≤ axialMomentum a i ↔ 0 ≤ axialMomentum a j by
    simp only [axialMomentumSign, hsame]
  have hpW : |axialMomentum a i - axialMomentum a j| ≤ W := hpq ▸ hW
  constructor
  · intro hi
    by_contra! hj
    rw [abs_of_nonneg (by linarith : 0 ≤ axialMomentum a i - axialMomentum a j)] at hpW
    have hbi := hb i
    have hbj := hb j
    rw [abs_of_nonneg hi] at hbi
    rw [abs_of_neg hj] at hbj
    rcases hout with hout | hout <;> linarith
  · intro hj
    by_contra! hi
    rw [abs_of_nonpos (by linarith : axialMomentum a i - axialMomentum a j ≤ 0)] at hpW
    have hbi := hb i
    have hbj := hb j
    rw [abs_of_neg hi] at hbi
    rw [abs_of_nonneg hj] at hbj
    rcases hout with hout | hout <;> linarith

def dividedSignedAxialEntry (a θ : ℝ) (B : ℤ → X →L[ℂ] X) (i j : ℤ) : X →L[ℂ] X :=
  (Class48.signedRowFactor (axialMomentumSign a i) (axialMomentumSign a j)
      (axialMomentum a i) (axialMomentum a j) θ / (θ : ℂ)) • B (i - j)

theorem dividedSignedAxialEntry_of_same_sign {a θ : ℝ} (hθ : 0 < θ)
    (B : ℤ → X →L[ℂ] X) (i j : ℤ) (h : axialMomentumSign a i = axialMomentumSign a j) :
    dividedSignedAxialEntry a θ B i j =
      ((|axialMomentum a i| + |axialMomentum a j| : ℝ) : ℂ) • B (i - j) := by
  rw [dividedSignedAxialEntry, ← h, Class48.signedRowFactor_sameSign, ← Complex.ofReal_div]
  have hdiv : axialMomentumSign a i * θ * (axialMomentum a i + axialMomentum a j) / θ =
      |axialMomentum a i| + |axialMomentum a j| := by
    rw [← axialMomentumSign_mul a i, ← axialMomentumSign_mul a j, ← h]
    field_simp
  rw [hdiv]

private theorem axialMomentum_abs_le (a : ℝ) (i : ℤ) :
    |axialMomentum a i| ≤ |(i : ℝ)| + |a| :=
  abs_add_le (i : ℝ) a

private theorem dividedSignedAxialEntry_norm_le {a θ M : ℝ} (hθ : 0 < θ)
    (B : ℤ → X →L[ℂ] X) (i j : ℤ) (hB : ‖B (i - j)‖ ≤ M)
    (h : axialMomentumSign a i = axialMomentumSign a j) :
    ‖dividedSignedAxialEntry a θ B i j‖ ≤
      (M * (1 + 2 * |a|)) * (1 + |(i : ℝ)| + |(j : ℝ)|) := by
  rw [dividedSignedAxialEntry_of_same_sign hθ B i j h, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
  have hsum : |axialMomentum a i| + |axialMomentum a j| ≤
      (1 + 2 * |a|) * (1 + |(i : ℝ)| + |(j : ℝ)|) := by
    nlinarith only [axialMomentum_abs_le a i, axialMomentum_abs_le a j,
      mul_nonneg (abs_nonneg a) (abs_nonneg (i : ℝ)),
      mul_nonneg (abs_nonneg a) (abs_nonneg (j : ℝ))]
  calc
    _ ≤ ((1 + 2 * |a|) * (1 + |(i : ℝ)| + |(j : ℝ)|)) * M :=
      mul_le_mul hsum hB (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- The exact divided signed axial entry has a uniform Class 60 IMS
error bound. The constant is independent of the imaginary shift and of
the transverse row space. -/
theorem dividedSignedAxialEntry_localization_error_le (F S : Finset ℤ) {a θ N W M : ℝ}
    (hθ : 0 < θ) (hN : 1 ≤ N) (hW : 0 ≤ W) (ha : W + |a| ≤ N) (hM : 0 ≤ M)
    (hS : ∀ s ∈ S, |(s : ℝ)| ≤ W) (B : ℤ → X →L[ℂ] X)
    (hzero : ∀ s ∉ S, B s = 0) (hB : ∀ s ∈ S, ‖B s‖ ≤ M)
    (u : PiLp 2 (fun _ : F => X)) :
    |axialQuadratic (axialLocalizationError N (dividedSignedAxialEntry a θ B)) u| ≤
      (S.card : ℝ) * ((M * (1 + 2 * |a|)) * (5 + W) * Real.pi ^ 2 * W ^ 2 / (8 * N)) *
        ‖u‖ ^ 2 := by
  apply axialLocalizationError_abs_quadratic_le F S hN hW (by positivity) hS
  · intro i j hij
    rw [dividedSignedAxialEntry, hzero _ hij, smul_zero]
  · intro i j hout
    by_cases hij : i - j ∈ S
    · have hw' : |(i : ℝ) - (j : ℝ)| ≤ W := by exact_mod_cast hS _ hij
      exact dividedSignedAxialEntry_norm_le hθ B i j (hB _ hij)
        (axialMomentumSign_eq_of_band_of_outer ha hw' hout)
    · rw [dividedSignedAxialEntry, hzero _ hij, smul_zero, norm_zero]
      positivity

end PeriodicAcoustic.Class60
