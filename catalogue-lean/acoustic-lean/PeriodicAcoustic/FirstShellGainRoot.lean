import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The smaller-root calculation for the first periodic Fourier shell
bound. The energy scale of the first shell is `4π²`. -/

noncomputable section

namespace PeriodicAcoustic

/-- The gain at which the first-shell comparison is saturated. Here `M`
is the material defect bound and `δ` is its first-shell coercivity. -/
def firstShellGainRoot (a M δ : ℝ) : ℝ :=
  let p := 4 * Real.pi ^ 2
  let E₀ := p * a
  let L := 2 * p * M + E₀ + δ
  (L - Real.sqrt (L ^ 2 - 4 * E₀ * δ)) / 2

private theorem firstShellGainRoot_spec {a M δ : ℝ} (ha : 0 < a) (hM : 0 < M) (hδ : 0 < δ) :
    let p := 4 * Real.pi ^ 2
    let t := firstShellGainRoot a M δ
    (0 < t ∧ t < p * a) ∧
      (a / 2 - t / (2*p) + M) * t = (a / 2 - t / (2*p)) * δ := by
  let p := 4 * Real.pi ^ 2
  let E₀ := p * a
  let R := 2 * p * M
  let L := R + E₀ + δ
  let D := L ^ 2 - 4 * E₀ * δ
  let t := (L - Real.sqrt D) / 2
  change (0 < t ∧ t < E₀) ∧
    (a / 2 - t / (2*p) + M) * t = (a / 2 - t / (2*p)) * δ
  have hp : 0 < p := by dsimp [p]; positivity
  have hE : 0 < E₀ := mul_pos hp ha
  have hR : 0 < R := mul_pos (mul_pos two_pos hp) hM
  have hL : 0 ≤ L := by dsimp [L]; linarith
  have hDsplit : D = (L - 2*E₀) ^ 2 + 4*E₀*R := by dsimp [D,L]; ring
  have hD : 0 ≤ D := by rw [hDsplit]; positivity
  have hs₁ : Real.sqrt D < L := calc
    _ < Real.sqrt (L ^ 2) := Real.sqrt_lt_sqrt hD (sub_lt_self _ (by positivity))
    _ = L := Real.sqrt_sq hL
  have hs₂ : L - 2*E₀ < Real.sqrt D := calc
    _ ≤ |L - 2*E₀| := le_abs_self _
    _ = Real.sqrt ((L - 2*E₀) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ < Real.sqrt D := by
      apply Real.sqrt_lt_sqrt (sq_nonneg _)
      rw [hDsplit]
      exact lt_add_of_pos_right _ (by positivity)
  have ht : t ^ 2 - L*t + E₀*δ = 0 := by
    have hs : (Real.sqrt D) ^ 2 = L ^ 2 - 4*E₀*δ := Real.sq_sqrt hD
    dsimp only [t]
    nlinarith only [hs]
  refine ⟨⟨by dsimp only [t]; linarith only [hs₁],
    by dsimp only [t]; linarith only [hs₂]⟩, ?_⟩
  have hid : (((a / 2 - t / (2*p) + M) * t) - (a / 2 - t / (2*p)) * δ) * (2*p) =
      -(t ^ 2 - L*t + E₀*δ) := by
    dsimp only [L,R,E₀]
    field_simp [hp.ne']
    ring
  rw [ht, neg_zero] at hid
  exact sub_eq_zero.mp ((mul_eq_zero.mp hid).resolve_right (by positivity))

theorem firstShellGainRoot_pos_lt {a M δ : ℝ} (ha : 0 < a) (hM : 0 < M) (hδ : 0 < δ) :
    0 < firstShellGainRoot a M δ ∧ firstShellGainRoot a M δ < (4 * Real.pi ^ 2) * a :=
  (firstShellGainRoot_spec ha hM hδ).1

theorem firstShellGainRoot_gain_identity {a M δ : ℝ} (ha : 0 < a) (hM : 0 < M) (hδ : 0 < δ) :
    let t := firstShellGainRoot a M δ
    (a / 2 - t / (2*(4 * Real.pi ^ 2)) + M) * t =
      (a / 2 - t / (2*(4 * Real.pi ^ 2))) * δ :=
  (firstShellGainRoot_spec ha hM hδ).2

theorem firstShellGainRoot_zero {a M : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M) :
    firstShellGainRoot a M 0 = 0 := by
  let p := 4 * Real.pi ^ 2
  let L := 2*p*M + p*a
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  change ((L + 0) - Real.sqrt ((L + 0) ^ 2 - 4*(p*a)*0)) / 2 = 0
  simp [Real.sqrt_sq hL]

end PeriodicAcoustic
