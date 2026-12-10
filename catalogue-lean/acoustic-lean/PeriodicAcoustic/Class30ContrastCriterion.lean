import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Scalar identities governing the exact first-harmonic crossing. -/

noncomputable section

namespace PeriodicAcoustic.Class30

def firstHarmonicContrast (r : ℝ) : ℝ := ((1+r)/(1-r))^2

def firstHarmonicAtanh (r : ℝ) : ℝ := (Real.log (1+r)-Real.log (1-r))/2

theorem firstHarmonicContrast_lt_exp_four_iff (r : ℝ) (hr : 0 ≤ r) (h₁ : r < 1) :
    firstHarmonicContrast r < Real.exp 4 ↔ firstHarmonicAtanh r < 1 := by
  have hp : 0 < 1+r := by linarith
  have hm : 0 < 1-r := by linarith
  have hc : 0 < firstHarmonicContrast r := sq_pos_of_pos (div_pos hp hm)
  have hlog := Real.log_lt_log_iff hc (Real.exp_pos (4 : ℝ))
  rw [Real.log_exp,firstHarmonicContrast,Real.log_pow,Real.log_div hp.ne' hm.ne'] at hlog
  constructor
  · intro h
    have hh := hlog.mpr h
    unfold firstHarmonicAtanh
    norm_num at hh
    linarith
  · intro h
    apply hlog.mp
    unfold firstHarmonicAtanh at h
    norm_num
    linarith

theorem firstHarmonicAtanh_nonneg (r : ℝ) (hr : 0 ≤ r) (h₁ : r < 1) :
    0 ≤ firstHarmonicAtanh r := by
  unfold firstHarmonicAtanh
  apply div_nonneg _ (by norm_num)
  exact sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith))

theorem hasSum_firstHarmonicBoundarySeries (r : ℝ) (hr : |r| < 1) (h₀ : r ≠ 0) :
    HasSum (fun n : ℕ => r^(2*n)/(2*(n : ℝ)+1)) (firstHarmonicAtanh r/r) := by
  have h := (Real.hasSum_log_sub_log_of_abs_lt_one hr).mul_left ((2*r)⁻¹)
  have hCoeff (n : ℕ) :
      (2*r)⁻¹*(2*(1/(2*(n : ℝ)+1))*r^(2*n+1)) = r^(2*n)/(2*(n : ℝ)+1) := by
    rw [pow_succ]
    field_simp [h₀]
  have hValue : (2*r)⁻¹*(Real.log (1+r)-Real.log (1-r)) = firstHarmonicAtanh r/r := by
    unfold firstHarmonicAtanh
    field_simp [h₀]
  simpa only [hCoeff,hValue] using h

theorem firstHarmonicBoundarySeries_zero :
    (∑' n : ℕ, (0 : ℝ)^(2*n)/(2*(n : ℝ)+1)) = 1 := by
  rw [tsum_eq_single 0]
  · norm_num
  · intro n hn
    have h : 2*n ≠ 0 := by omega
    simp [zero_pow h]

def axialHeightPenalty (τ : ℝ) : ℝ := (Real.pi^2+τ^2)/(2*Real.pi*τ)

theorem one_le_axialHeightPenalty (τ : ℝ) (hτ : 0 < τ) :
    1 ≤ axialHeightPenalty τ := by
  apply (le_div_iff₀ (by positivity : 0 < 2*Real.pi*τ)).mpr
  nlinarith only [sq_nonneg (τ-Real.pi)]

theorem axialHeightPenalty_pi : axialHeightPenalty Real.pi = 1 := by
  apply (div_eq_iff (by positivity : 2*Real.pi*Real.pi ≠ 0)).mpr
  ring

/-- The strict source contrast is equivalent to the existence of a
positive height satisfying the exact rank-one normalized inequality. -/
theorem exists_axialHeight_lt_one_iff (r : ℝ) (hr : 0 ≤ r) (h₁ : r < 1) :
    (∃ τ > 0, axialHeightPenalty τ*firstHarmonicAtanh r < 1) ↔
      firstHarmonicContrast r < Real.exp 4 := by
  rw [firstHarmonicContrast_lt_exp_four_iff r hr h₁]
  constructor
  · rintro ⟨τ,hτ,h⟩
    have hle := mul_le_mul_of_nonneg_right (one_le_axialHeightPenalty τ hτ)
      (firstHarmonicAtanh_nonneg r hr h₁)
    exact (by simpa only [one_mul] using hle : firstHarmonicAtanh r ≤ _).trans_lt h
  · intro h
    exact ⟨Real.pi,Real.pi_pos,by simpa only [axialHeightPenalty_pi,one_mul] using h⟩

/-- Source factorization parameters obtained from the actual mean and
modulus of the harmonic, including the zero-harmonic case. -/
theorem exists_firstHarmonic_factorization (μ a : ℝ) (ha : 0 ≤ a) (hμ : 2*a < μ) :
    ∃ κ r : ℝ, 0 < κ ∧ 0 ≤ r ∧ r < 1 ∧ μ = κ*(1+r^2) ∧ a = κ*r := by
  let Δ := μ^2-4*a^2
  have hΔ : 0 ≤ Δ := by
    dsimp [Δ]
    nlinarith only [mul_pos (show 0 < μ-2*a by linarith) (show 0 < μ+2*a by linarith)]
  let κ := (μ+Real.sqrt Δ)/2
  let r := a/κ
  have hκa : a < κ := by dsimp [κ]; linarith only [hμ,Real.sqrt_nonneg Δ]
  have hκ : 0 < κ := ha.trans_lt hκa
  have hr₀ : 0 ≤ r := div_nonneg ha hκ.le
  have hr₁ : r < 1 := (div_lt_one hκ).mpr hκa
  have hpoly : κ^2-μ*κ+a^2 = 0 := by
    dsimp [κ]
    nlinarith only [show (Real.sqrt Δ)^2 = μ^2-4*a^2 from Real.sq_sqrt hΔ]
  refine ⟨κ,r,hκ,hr₀,hr₁,?_,?_⟩
  · dsimp only [r]
    field_simp
    nlinarith only [hpoly]
  · calc
      a = (a/κ)*κ := (div_mul_cancel₀ a hκ.ne').symm
      _ = κ*r := mul_comm _ _

end PeriodicAcoustic.Class30
