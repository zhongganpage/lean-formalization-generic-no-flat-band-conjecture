import PeriodicAcoustic.R030MagneticProjector
import Mathlib.Tactic.FieldSimp

/-! Explicit local frames for the positive Pauli line over the sphere. -/

noncomputable section

open scoped Matrix

namespace PeriodicAcoustic.Remark030

def sphereProjector (a b c : ℝ) : MagneticMatrix :=
  (1 / 2 : ℂ) • (1 + pauli a b c)

def northPauliFrame (a b c : ℝ) : Fin 2 → ℂ :=
  ![(1 : ℂ) + c, (a : ℂ) + Complex.I*b]

def southPauliFrame (a b c : ℝ) : Fin 2 → ℂ :=
  ![(a : ℂ) - Complex.I*b, (1 : ℂ) - c]

private theorem transverse_product {a b c : ℝ} (h : a^2+b^2+c^2 = 1) :
    ((a : ℂ)-Complex.I*b)*((a : ℂ)+Complex.I*b) = 1-(c : ℂ)^2 := by
  have hreal : a^2+b^2 = 1-c^2 := by linarith
  calc
    _ = (a : ℂ)^2-Complex.I^2*(b : ℂ)^2 := by ring
    _ = (a : ℂ)^2+(b : ℂ)^2 := by rw [Complex.I_sq]; ring
    _ = _ := by exact_mod_cast hreal

theorem sphereProjector_northPauliFrame {a b c : ℝ} (h : a^2+b^2+c^2 = 1) :
    (sphereProjector a b c).mulVec (northPauliFrame a b c) = northPauliFrame a b c := by
  have hc : (a : ℂ)^2+(b : ℂ)^2+(c : ℂ)^2 = 1 := by exact_mod_cast h
  ext i
  fin_cases i
  · simp [sphereProjector, northPauliFrame, pauli, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring_nf
    rw [Complex.I_sq]
    linear_combination (1 / 2 : ℂ) * hc
  · simp [sphereProjector, northPauliFrame, pauli, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring

theorem sphereProjector_southPauliFrame {a b c : ℝ} (h : a^2+b^2+c^2 = 1) :
    (sphereProjector a b c).mulVec (southPauliFrame a b c) = southPauliFrame a b c := by
  have hc : (a : ℂ)^2+(b : ℂ)^2+(c : ℂ)^2 = 1 := by exact_mod_cast h
  ext i
  fin_cases i
  · simp [sphereProjector, southPauliFrame, pauli, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · simp [sphereProjector, southPauliFrame, pauli, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring_nf
    rw [Complex.I_sq]
    linear_combination (1 / 2 : ℂ) * hc

theorem northPauliFrame_ne_zero {a b c : ℝ} (hc : -1 < c) :
    northPauliFrame a b c ≠ 0 := by
  intro hf
  have he := congrFun hf (0 : Fin 2)
  have h0 : (1 : ℂ) + c = 0 := he
  have hr := congrArg Complex.re h0
  simp only [Complex.add_re,Complex.one_re,Complex.ofReal_re,Complex.zero_re] at hr
  linarith

theorem southPauliFrame_ne_zero {a b c : ℝ} (hc : c < 1) :
    southPauliFrame a b c ≠ 0 := by
  intro hf
  have he := congrFun hf (1 : Fin 2)
  have h0 : (1 : ℂ) - c = 0 := he
  have hr := congrArg Complex.re h0
  simp only [Complex.sub_re,Complex.one_re,Complex.ofReal_re,Complex.zero_re] at hr
  linarith

theorem pauliFrame_transition {a b c : ℝ}
    (h : a^2+b^2+c^2 = 1) (hc : -1 < c) :
    southPauliFrame a b c =
      (((a : ℂ)-Complex.I*b)/(1+c)) • northPauliFrame a b c := by
  have hden : (1 : ℂ) + c ≠ 0 := by
    exact_mod_cast (show (1 : ℝ) + c ≠ 0 by linarith)
  ext i
  fin_cases i
  · change ((a : ℂ)-Complex.I*b) = (((a : ℂ)-Complex.I*b)/(1+c))*((1 : ℂ)+c)
    rw [div_mul_cancel₀ _ hden]
  · change (1 : ℂ)-c = (((a : ℂ)-Complex.I*b)/(1+c))*((a : ℂ)+Complex.I*b)
    rw [div_mul_eq_mul_div, transverse_product h, eq_div_iff hden]
    ring

theorem projector_eq_sphereProjector (x y : ℝ) :
    projector x y = sphereProjector (normalizedTexture x y 0)
      (normalizedTexture x y 1) (normalizedTexture x y 2) := rfl

end PeriodicAcoustic.Remark030
