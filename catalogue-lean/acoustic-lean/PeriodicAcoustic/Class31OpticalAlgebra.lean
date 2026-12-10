import PeriodicAcoustic.TrigTensor
import Mathlib.Data.Matrix.Reflection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The coefficient algebra in Class 31's exact optical example. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators Matrix

namespace PeriodicAcoustic.Class31

def opticalCosine (z q : ℝ) : ℝ := z+q*(1-z^2)
def opticalRadicand (z q : ℝ) : ℝ := 1-2*q*z-q^2*(1-z^2)
def opticalAngularJacobian (z q : ℝ) : ℝ := 1-2*q*z

theorem opticalCosine_square (z q : ℝ) :
    1-(opticalCosine z q)^2 = (1-z^2)*opticalRadicand z q := by
  unfold opticalCosine opticalRadicand
  ring

theorem opticalAngularJacobian_pos {z q : ℝ} (hz : |z| ≤ 1) (hq : |q| < 1/2) :
    0 < opticalAngularJacobian z q := by
  have hb : |q*z| ≤ |q| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hz
  unfold opticalAngularJacobian
  linarith only [le_abs_self (q*z),hb,hq]

theorem opticalRadicand_pos {z q : ℝ} (hz : |z| ≤ 1) (hq : |q| < 1/2) :
    0 < opticalRadicand z q := by
  have hb : |q*z| ≤ |q| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hz
  have h₁ : |q| < 1-q*z := by linarith only [le_abs_self (q*z),hb,hq]
  have h₂ : 0 ≤ 1-q*z := (abs_nonneg q).trans h₁.le
  have hs := (sq_lt_sq₀ (abs_nonneg q) h₂).mpr h₁
  rw [sq_abs] at hs
  unfold opticalRadicand
  nlinarith only [hs]

/-- Ordered as (s, Y₁, Y₂). The aligned reference depends only on its
last coordinate through the optical mean `m`. -/
def opticalReference (m d β : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(m^2)⁻¹,d^2*β*(m^2)⁻¹,0;
    d^2*β*(m^2)⁻¹,d^2,0;
    0,0,d^2]

def opticalDirection (d β : ℝ) : Fin 3 → ℝ := ![-d^2*β,1,0]

theorem opticalReference_mulVec (m d β : ℝ) :
    (opticalReference m d β) *ᵥ opticalDirection d β =
      ![0,d^2*(1-d^2*β^2*(m^2)⁻¹),0] := by
  funext i
  fin_cases i <;> simp [opticalReference,opticalDirection,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  all_goals ring

theorem opticalReference_weight_pos {m d β : ℝ} (hm : 0 < m) (hd : 0 < d)
    (hsmall : d^2*β^2 < m^2) : 0 < d^2*(1-d^2*β^2*(m^2)⁻¹) := by
  have hm₂ : 0 < m^2 := by positivity
  have hb : d^2*β^2/(m^2) < 1 := (div_lt_iff₀ hm₂).2 (by simpa using hsmall)
  rw [← div_eq_mul_inv]
  exact mul_pos (by positivity) (sub_pos.mpr hb)

/-- Cholesky identity for the reference quadratic form. -/
theorem opticalReference_quadratic (m d β : ℝ) (x : Fin 3 → ℝ) :
    (∑ i, ∑ j, opticalReference m d β i j * (x i*x j)) =
      (m^2)⁻¹*(x 0+d^2*β*x 1)^2 +
        d^2*(1-d^2*β^2*(m^2)⁻¹)*(x 1)^2 + d^2*(x 2)^2 := by
  simp [Fin.sum_univ_three,opticalReference]
  ring

theorem opticalReference_quadratic_pos {m d β : ℝ} (hm : 0 < m) (hd : 0 < d)
    (hsmall : d^2*β^2 < m^2) {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    0 < ∑ i, ∑ j, opticalReference m d β i j * (x i*x j) := by
  rw [opticalReference_quadratic]
  have hθ := opticalReference_weight_pos hm hd hsmall
  have h₀ : 0 ≤ (m^2)⁻¹*(x 0+d^2*β*x 1)^2 := by positivity
  have h₁ : 0 ≤ d^2*(1-d^2*β^2*(m^2)⁻¹)*(x 1)^2 := by positivity
  have h₂ : 0 ≤ d^2*(x 2)^2 := by positivity
  by_cases hz₂ : x 2 = 0
  · by_cases hz₁ : x 1 = 0
    · have hz₀ : x 0 ≠ 0 := by
        intro h
        exact hx (funext fun i => by fin_cases i <;> assumption)
      rw [hz₁]
      simp only [mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0),add_zero]
      positivity
    · have hpos := mul_pos hθ (sq_pos_of_ne_zero hz₁)
      linarith only [h₀,h₂,hpos]
  · have hpos := mul_pos (sq_pos_of_pos hd) (sq_pos_of_ne_zero hz₂)
    linarith only [h₀,h₁,hpos]

/-- The derivative in laboratory coordinates. Here `a, b, c` are the
three derivatives of the longitudinal optical coordinate, and `h = √R`. -/
def opticalDerivative (a b c j₁ j₂ h : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![a,b,c;0,1,0;0,j₁/h,j₂/h]

def opticalInverseDerivative (a b c j₁ j₂ h : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1/a,(-b*j₂+c*j₁)/(a*j₂),-h*c/(a*j₂);
    0,1,0;
    0,-j₁/j₂,h/j₂]

theorem opticalDerivative_mul_inverse {a b c j₁ j₂ h : ℝ}
    (ha : a ≠ 0) (hj₂ : j₂ ≠ 0) (hh : h ≠ 0) :
    opticalDerivative a b c j₁ j₂ h * opticalInverseDerivative a b c j₁ j₂ h = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [opticalDerivative,opticalInverseDerivative,Matrix.mul_apply,Fin.sum_univ_three]
  all_goals field_simp
  all_goals ring

theorem opticalInverse_mul_derivative {a b c j₁ j₂ h : ℝ}
    (ha : a ≠ 0) (hj₂ : j₂ ≠ 0) (hh : h ≠ 0) :
    opticalInverseDerivative a b c j₁ j₂ h * opticalDerivative a b c j₁ j₂ h = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [opticalDerivative,opticalInverseDerivative,Matrix.mul_apply,Fin.sum_univ_three]
  all_goals field_simp
  all_goals ring

def clearedSColumn (j₂ : ℝ) : Fin 3 → ℝ := ![j₂,0,0]
def clearedYColumn (a b c j₁ j₂ : ℝ) : Fin 3 → ℝ := ![-b*j₂+c*j₁,a*j₂,-a*j₁]
def clearedZColumn (a c : ℝ) : Fin 3 → ℝ := ![-c,0,a]

/-- This is the laboratory coefficient after all inverse derivatives have
been eliminated. Every entry is polynomial in the displayed data. -/
def clearedOpticalTensor (m d β a b c j₁ j₂ R f₀ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j =>
    let U := clearedSColumn j₂
    let V := clearedYColumn a b c j₁ j₂
    let W := clearedZColumn a c
    f₀^2*(U i*U j+d^2*β*(U i*V j+V i*U j)+d^2*m^2*(V i*V j+R*W i*W j))

theorem clearedOpticalTensor_symmetric (m d β a b c j₁ j₂ R f₀ : ℝ) (i j : Fin 3) :
    clearedOpticalTensor m d β a b c j₁ j₂ R f₀ i j =
      clearedOpticalTensor m d β a b c j₁ j₂ R f₀ j i := by
  unfold clearedOpticalTensor
  ring

/-- Exact cancellation of the optical denominators. The third inverse
column contributes only through `h² = R`. -/
theorem clearedOpticalTensor_eq_pullback {m d β a b c j₁ j₂ h f₀ : ℝ}
    (hm : m ≠ 0) (ha : a ≠ 0) (hj₂ : j₂ ≠ 0) :
    clearedOpticalTensor m d β a b c j₁ j₂ (h^2) f₀ =
      (j₂*f₀*m*a)^2 • (opticalInverseDerivative a b c j₁ j₂ h *
        opticalReference m d β * (opticalInverseDerivative a b c j₁ j₂ h)ᵀ) := by
  ext i j
  simp only [Matrix.smul_apply,Matrix.mul_apply,Fin.sum_univ_three,Matrix.transpose_apply,smul_eq_mul]
  fin_cases i <;> fin_cases j
  all_goals
    simp [clearedOpticalTensor,clearedSColumn,clearedYColumn,clearedZColumn,
      opticalReference,opticalInverseDerivative]
  all_goals field_simp
  all_goals ring

end PeriodicAcoustic.Class31
