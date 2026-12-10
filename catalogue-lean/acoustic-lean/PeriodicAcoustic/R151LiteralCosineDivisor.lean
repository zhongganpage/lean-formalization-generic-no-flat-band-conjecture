import PeriodicAcoustic.R151ResonanceLengths
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Interpret the integer resonance test for the actual literal cosine divisors. -/

namespace PeriodicAcoustic.Remark151

noncomputable section

def literalPlusDivisor (x z : ℤ) (θ : ℝ) : ℝ :=
  (1+Real.cos θ/10)*(x : ℝ) + (1-Real.cos θ/10)*(z : ℝ)

def literalMinusDivisor (x z : ℤ) (θ : ℝ) : ℝ := literalPlusDivisor x (-z) θ

private theorem literalPlusDivisor_scaled (x z : ℤ) (θ : ℝ) :
    10 * literalPlusDivisor x z θ =
      10*((x : ℝ)+(z : ℝ)) + ((x : ℝ)-(z : ℝ))*Real.cos θ := by
  unfold literalPlusDivisor
  ring

theorem plusZero_iff_literalDivisor (x z : ℤ) (hn : x ≠ 0 ∨ z ≠ 0) :
    plusZero x z ↔ ∃ θ : ℝ, literalPlusDivisor x z θ = 0 := by
  constructor
  · intro h
    have hw : 10*|((x : ℝ)+(z : ℝ))| ≤ |(x : ℝ)-(z : ℝ)| := by exact_mod_cast h.2
    have hd : (x : ℝ)-(z : ℝ) ≠ 0 := by
      intro hz
      have hix : x-z=0 := by exact_mod_cast hz
      have hbound := h.2
      rw [hix,abs_zero] at hbound
      have hs : x+z=0 := by
        have hu := abs_nonneg (x+z)
        have hh : |x+z|=0 := by omega
        exact abs_eq_zero.mp hh
      omega
    let v := -(10*((x : ℝ)+(z : ℝ))) / ((x : ℝ)-(z : ℝ))
    have hv : |v| ≤ 1 := by
      rw [show |v| = (10*|((x : ℝ)+(z : ℝ))|) / |(x : ℝ)-(z : ℝ)| by
        simp only [v,abs_div,abs_neg,abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10)]]
      exact (div_le_one (abs_pos.mpr hd)).mpr hw
    refine ⟨Real.arccos v,?_⟩
    have hv' := abs_le.mp hv
    have hcos := Real.cos_arccos hv'.1 hv'.2
    have he := literalPlusDivisor_scaled x z (Real.arccos v)
    rw [hcos] at he
    have hcancel : ((x : ℝ)-(z : ℝ))*v = -(10*((x : ℝ)+(z : ℝ))) := by
      dsimp [v]
      field_simp
    rw [hcancel] at he
    linarith
  · rintro ⟨θ,hθ⟩
    have he := literalPlusDivisor_scaled x z θ
    rw [hθ,mul_zero] at he
    have hq : 10*((x : ℝ)+(z : ℝ)) = -(((x : ℝ)-(z : ℝ))*Real.cos θ) := by linarith
    refine ⟨hn,?_⟩
    have hw : 10*|((x : ℝ)+(z : ℝ))| ≤ |(x : ℝ)-(z : ℝ)| := by
      calc
        _ = |10*((x : ℝ)+(z : ℝ))| := by rw [abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10)]
        _ = |(x : ℝ)-(z : ℝ)| * |Real.cos θ| := by rw [hq,abs_neg,abs_mul]
        _ ≤ _ := mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one θ)
    exact_mod_cast hw

theorem minusZero_iff_literalDivisor (x z : ℤ) (hn : x ≠ 0 ∨ z ≠ 0) :
    minusZero x z ↔ ∃ θ : ℝ, literalMinusDivisor x z θ = 0 := by
  exact plusZero_iff_literalDivisor x (-z) (by omega)

theorem literal_plus_before_first_smooth (N x z : ℤ) (hN : 3 ≤ N)
    (hn : x ≠ 0 ∨ z ≠ 0) (hcost : twoGeneratorWordCost N x z < N+2) :
    (∀ θ, literalPlusDivisor x z θ ≠ 0) ∧
      ContDiff ℝ ⊤ (fun θ => (literalPlusDivisor x z θ)⁻¹) := by
  have hne (θ : ℝ) : literalPlusDivisor x z θ ≠ 0 := by
    intro hz
    exact hcost.not_ge (first_plus_geometric_zero N x z hN ((plusZero_iff_literalDivisor x z hn).mpr ⟨θ,hz⟩)).1
  refine ⟨hne,?_⟩
  have hdiv : ContDiff ℝ ⊤ (literalPlusDivisor x z) := by unfold literalPlusDivisor; fun_prop
  exact hdiv.inv hne

theorem literal_minus_before_first_smooth (N x z : ℤ) (hN : 3 ≤ N)
    (hn : x ≠ 0 ∨ z ≠ 0) (hcost : twoGeneratorWordCost N x z < N) :
    (∀ θ, literalMinusDivisor x z θ ≠ 0) ∧
      ContDiff ℝ ⊤ (fun θ => (literalMinusDivisor x z θ)⁻¹) := by
  have hne (θ : ℝ) : literalMinusDivisor x z θ ≠ 0 := by
    intro hz
    exact hcost.not_ge (first_minus_geometric_zero N x z hN ((minusZero_iff_literalDivisor x z hn).mpr ⟨θ,hz⟩)).1
  refine ⟨hne,?_⟩
  have hdiv : ContDiff ℝ ⊤ (literalMinusDivisor x z) := by unfold literalMinusDivisor literalPlusDivisor; fun_prop
  exact hdiv.inv hne

theorem literal_first_labels_cosine (θ : ℝ) :
    literalPlusDivisor (-1) 1 θ = -Real.cos θ/5 ∧
    literalPlusDivisor 1 (-1) θ = Real.cos θ/5 ∧
    literalMinusDivisor 1 1 θ = Real.cos θ/5 ∧
    literalMinusDivisor (-1) (-1) θ = -Real.cos θ/5 := by
  norm_num only [literalPlusDivisor,literalMinusDivisor,Int.cast_neg,Int.cast_one,neg_neg]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring


end

end PeriodicAcoustic.Remark151
