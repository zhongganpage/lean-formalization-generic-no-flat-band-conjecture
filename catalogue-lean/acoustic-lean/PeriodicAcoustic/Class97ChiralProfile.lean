import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The literal transverse profiles in the Class 97 graph example have no
reflection center. This persists under the prescribed small Q³ factor. -/

open Set

namespace PeriodicAcoustic.Class97

noncomputable def chiralProfile (x : ℝ) : ℝ :=
  3 + Real.cos (2 * Real.pi * x) / 10 + Real.sin (4 * Real.pi * x) / 10

noncomputable def chiralWeightedProfile (r x : ℝ) : ℝ :=
  (1 + r ^ 2 - 2 * r * Real.cos (2 * Real.pi * x)) ^ 3 * chiralProfile x

private theorem cosTwoPi_periodic : Function.Periodic (fun x : ℝ => Real.cos (2 * Real.pi * x)) 1 := by
  intro x
  change Real.cos (2 * Real.pi * (x + 1)) = Real.cos (2 * Real.pi * x)
  rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring, Real.cos_add_two_pi]

private theorem sinFourPi_periodic : Function.Periodic (fun x : ℝ => Real.sin (4 * Real.pi * x)) 1 := by
  intro x
  change Real.sin (4 * Real.pi * (x + 1)) = Real.sin (4 * Real.pi * x)
  rw [show 4 * Real.pi * (x + 1) = 4 * Real.pi * x + 2 * Real.pi + 2 * Real.pi by ring,
    Real.sin_add_two_pi, Real.sin_add_two_pi]

theorem chiralWeightedProfile_periodic (r : ℝ) : Function.Periodic (chiralWeightedProfile r) 1 := by
  intro x
  simp only [chiralWeightedProfile, chiralProfile, show Real.cos (2 * Real.pi * (x + 1)) =
    Real.cos (2 * Real.pi * x) from cosTwoPi_periodic x, show Real.sin (4 * Real.pi * (x + 1)) =
    Real.sin (4 * Real.pi * x) from sinFourPi_periodic x]

private theorem chiralProfile_difference (a t : ℝ) :
    chiralProfile (a + t) - chiralProfile (a - t) =
      -(Real.sin (2 * Real.pi * a) * Real.sin (2 * Real.pi * t)) / 5 +
        Real.cos (4 * Real.pi * a) * Real.sin (4 * Real.pi * t) / 5 := by
  simp only [chiralProfile, mul_add, mul_sub, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
  ring

/-- Two explicit evaluations already rule out every reflection center
of the source profile, without choosing a Fourier convention. -/
theorem chiralProfile_twoPoints_noReflection (a : ℝ) :
    ¬ (chiralProfile (a + 1 / 4) = chiralProfile (a - 1 / 4) ∧
      chiralProfile (a + 1 / 8) = chiralProfile (a - 1 / 8)) := by
  rintro ⟨h₁, h₂⟩
  have hSin := chiralProfile_difference a (1 / 4)
  rw [sub_eq_zero.mpr h₁, show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring,
    show 4 * Real.pi * (1 / 4) = Real.pi by ring, Real.sin_pi_div_two, Real.sin_pi] at hSin
  have hs : Real.sin (2 * Real.pi * a) = 0 := by linarith
  have hCos := chiralProfile_difference a (1 / 8)
  rw [sub_eq_zero.mpr h₂, hs, show 4 * Real.pi * (1 / 8) = Real.pi / 2 by ring, Real.sin_pi_div_two] at hCos
  have hc : Real.cos (4 * Real.pi * a) = 0 := by linarith
  rw [show 4 * Real.pi * a = 2 * (2 * Real.pi * a) by ring, Real.cos_two_mul] at hc
  nlinarith only [hc, Real.sin_sq_add_cos_sq (2 * Real.pi * a), congrArg (fun x : ℝ => x ^ 2) hs]

theorem chiralProfile_noReflection (a : ℝ) :
    ¬ ∀ t, chiralProfile (a + t) = chiralProfile (a - t) :=
  fun h => chiralProfile_twoPoints_noReflection a ⟨h _, h _⟩

private theorem chiralProfile_abs_le (x : ℝ) : |chiralProfile x| ≤ 16 / 5 := by
  have hc := Real.abs_cos_le_one (2 * Real.pi * x)
  have hs := Real.abs_sin_le_one (4 * Real.pi * x)
  rw [chiralProfile]
  calc
    _ ≤ |3 + Real.cos (2 * Real.pi * x) / 10| + |Real.sin (4 * Real.pi * x) / 10| := abs_add_le _ _
    _ ≤ |(3 : ℝ)| + |Real.cos (2 * Real.pi * x) / 10| + |Real.sin (4 * Real.pi * x) / 10| :=
      add_le_add_left (abs_add_le _ _) _
    _ ≤ _ := by
      rw [abs_div, abs_div]
      norm_num
      linarith

private theorem chiralWeightedProfile_close (r x : ℝ) (hr : |r| < 1 / 10000) :
    |chiralWeightedProfile r x - chiralProfile x| ≤ 1 / 40 := by
  let q := 1 + r ^ 2 - 2 * r * Real.cos (2 * Real.pi * x)
  have hR : |r| ≤ 1 := by linarith
  have hR₂ : |r| ^ 2 ≤ |r| := by
    nlinarith [mul_nonneg (abs_nonneg r) (show 0 ≤ 1 - |r| by linarith)]
  have hQ₁ : |q - 1| ≤ 3 * |r| := by
    calc
      _ = |r ^ 2 - 2 * r * Real.cos (2 * Real.pi * x)| := by congr 1; dsimp [q]; ring
      _ ≤ |r ^ 2| + |2 * r * Real.cos (2 * Real.pi * x)| := abs_sub _ _
      _ = |r| ^ 2 + 2 * |r| * |Real.cos (2 * Real.pi * x)| := by
        rw [abs_pow, abs_mul, abs_mul, abs_of_pos (by norm_num : 0 < (2 : ℝ))]
      _ ≤ |r| + 2 * |r| * 1 := add_le_add hR₂
        (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity))
      _ = _ := by ring
  have hQ : |q| ≤ 4 := by
    have hQ' : |q| ≤ |(1 : ℝ)| + |q - 1| := by
      simpa only [show 1 + (q - 1) = q by ring] using abs_add_le (1 : ℝ) (q - 1)
    rw [abs_one] at hQ'
    linarith
  have hQ₂ : |q ^ 2 + q + 1| ≤ 21 := by
    have h₂ := pow_le_pow_left₀ (abs_nonneg q) hQ 2
    calc
      _ ≤ |q ^ 2 + q| + |(1 : ℝ)| := abs_add_le _ _
      _ ≤ |q ^ 2| + |q| + |(1 : ℝ)| := add_le_add_left (abs_add_le _ _) _
      _ ≤ _ := by rw [abs_pow, abs_one]; linarith
  calc
    _ = |q - 1| * |q ^ 2 + q + 1| * |chiralProfile x| := by
      change |q ^ 3 * chiralProfile x - chiralProfile x| = _
      rw [show q ^ 3 * chiralProfile x - chiralProfile x =
        (q - 1) * (q ^ 2 + q + 1) * chiralProfile x by ring, abs_mul, abs_mul]
    _ ≤ (3 * |r| * 21) * (16 / 5) := mul_le_mul
      (mul_le_mul hQ₁ hQ₂ (abs_nonneg _) (by positivity))
      (chiralProfile_abs_le x) (abs_nonneg _) (by positivity)
    _ ≤ _ := by linarith

/-- The native chiral obstruction survives the literal multiplication by
Q³, uniformly over all possible reflection centers. -/
theorem chiralWeightedProfile_noReflection_small :
    ∃ δ > (0 : ℝ), ∀ r, |r| < δ → ∀ a,
      ¬ ∀ t, chiralWeightedProfile r (a + t) = chiralWeightedProfile r (a - t) := by
  refine ⟨1 / 10000, by norm_num, fun r hr a h => ?_⟩
  have hdiff (t : ℝ) : |chiralProfile (a + t) - chiralProfile (a - t)| ≤ 1 / 20 := by
    rw [show chiralProfile (a + t) - chiralProfile (a - t) =
      (chiralProfile (a + t) - chiralWeightedProfile r (a + t)) +
        (chiralWeightedProfile r (a - t) - chiralProfile (a - t)) by rw [h t]; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_sub_comm (chiralProfile (a + t)) (chiralWeightedProfile r (a + t))]
    linarith only [chiralWeightedProfile_close r (a + t) hr, chiralWeightedProfile_close r (a - t) hr]
  have hSin := hdiff (1 / 4)
  rw [chiralProfile_difference, show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring,
    show 4 * Real.pi * (1 / 4) = Real.pi by ring, Real.sin_pi_div_two, Real.sin_pi] at hSin
  rw [abs_le] at hSin
  have hs : |Real.sin (2 * Real.pi * a)| ≤ 1 / 4 := by
    exact abs_le.mpr ⟨by linarith only [hSin.2], by linarith only [hSin.1]⟩
  have hCos := hdiff (1 / 8)
  rw [chiralProfile_difference, show 4 * Real.pi * (1 / 8) = Real.pi / 2 by ring,
    Real.sin_pi_div_two, abs_le] at hCos
  have hproduct : Real.sin (2 * Real.pi * a) * Real.sin (2 * Real.pi * (1 / 8)) ≤ 1 / 4 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    simpa only [mul_one] using mul_le_mul hs (Real.abs_sin_le_one _) (abs_nonneg _) (by norm_num)
  have hcos : Real.cos (4 * Real.pi * a) ≤ 1 / 2 := by linarith only [hCos.2, hproduct]
  have hs₂ : Real.sin (2 * Real.pi * a) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [show 4 * Real.pi * a = 2 * (2 * Real.pi * a) by ring, Real.cos_two_mul] at hcos
  nlinarith only [hcos, hs₂, Real.sin_sq_add_cos_sq (2 * Real.pi * a)]

end PeriodicAcoustic.Class97
