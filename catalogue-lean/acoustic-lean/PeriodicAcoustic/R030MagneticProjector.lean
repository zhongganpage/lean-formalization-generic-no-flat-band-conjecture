import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The literal two-channel magnetic projector and its preserved splitting. -/

noncomputable section

open scoped Matrix ComplexConjugate

namespace PeriodicAcoustic.Remark030

abbrev MagneticMatrix := Matrix (Fin 2) (Fin 2) ℂ

def pauli (x y z : ℂ) : MagneticMatrix :=
  !![z, x - Complex.I * y; x + Complex.I * y, -z]

theorem pauli_sq (x y z : ℂ) : pauli x y z * pauli x y z =
    (x ^ 2 + y ^ 2 + z ^ 2) • (1 : MagneticMatrix) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauli, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [Complex.I_sq]

theorem pauli_commutator (x y z a b c : ℂ) :
    pauli x y z * pauli a b c - pauli a b c * pauli x y z =
      (2 * Complex.I) • pauli (y*c-z*b) (z*a-x*c) (x*b-y*a) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauli] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

theorem pauli_hermitian (x y z : ℝ) : (pauli x y z).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauli, Matrix.conjTranspose_apply, sub_eq_add_neg]

def texture (x y : ℝ) : Fin 3 → ℝ :=
  ![Real.sin (2 * Real.pi * x), Real.sin (2 * Real.pi * y),
    1 + Real.cos (2 * Real.pi * x) + Real.cos (2 * Real.pi * y)]

def textureNormSq (x y : ℝ) : ℝ :=
  (texture x y 0)^2 + (texture x y 1)^2 + (texture x y 2)^2

theorem textureNormSq_eq (x y : ℝ) :
    textureNormSq x y =
      1 + 2 * (1 + Real.cos (2 * Real.pi * x)) * (1 + Real.cos (2 * Real.pi * y)) := by
  simp [textureNormSq, texture]
  linear_combination Real.sin_sq_add_cos_sq (2 * Real.pi * x) +
    Real.sin_sq_add_cos_sq (2 * Real.pi * y)

theorem textureNormSq_one_le (x y : ℝ) : 1 ≤ textureNormSq x y := by
  rw [textureNormSq_eq]
  have hx := Real.neg_one_le_cos (2 * Real.pi * x)
  have hy := Real.neg_one_le_cos (2 * Real.pi * y)
  exact le_add_of_nonneg_right (mul_nonneg (by linarith) (by linarith))

def normalizedTexture (x y : ℝ) (i : Fin 3) : ℝ :=
  texture x y i / Real.sqrt (textureNormSq x y)

theorem normalizedTexture_unit (x y : ℝ) :
    (normalizedTexture x y 0)^2 + (normalizedTexture x y 1)^2 +
      (normalizedTexture x y 2)^2 = 1 := by
  have hq : 0 < textureNormSq x y := zero_lt_one.trans_le (textureNormSq_one_le _ _)
  simp only [normalizedTexture, div_pow, ← add_div, Real.sq_sqrt hq.le]
  change textureNormSq x y / textureNormSq x y = 1
  exact div_self hq.ne'

def projector (x y : ℝ) : MagneticMatrix :=
  (1 / 2 : ℂ) • (1 + pauli (normalizedTexture x y 0)
    (normalizedTexture x y 1) (normalizedTexture x y 2))

theorem projector_idempotent (x y : ℝ) : projector x y * projector x y = projector x y := by
  let N := pauli (normalizedTexture x y 0) (normalizedTexture x y 1) (normalizedTexture x y 2)
  have hN : N * N = 1 := by
    have h : ((normalizedTexture x y 0 : ℂ)^2 + (normalizedTexture x y 1 : ℂ)^2 +
        (normalizedTexture x y 2 : ℂ)^2) = 1 := by exact_mod_cast normalizedTexture_unit x y
    simp [N, pauli_sq, h]
  change ((1 / 2 : ℂ) • (1 + N)) * ((1 / 2 : ℂ) • (1 + N)) =
    (1 / 2 : ℂ) • (1 + N)
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul,
    mul_one, one_mul, hN, smul_add, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem projector_hermitian (x y : ℝ) : (projector x y).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [projector, pauli, Matrix.conjTranspose_apply, sub_eq_add_neg] <;> ring

theorem projector_trace (x y : ℝ) : (projector x y).trace = 1 := by
  simp [projector, Matrix.trace, Fin.sum_univ_two, pauli]
  ring

private theorem half_of_sin_zero {x : ℝ} (hx : 0 ≤ x ∧ x < 1)
    (h : Real.sin (2 * Real.pi * x) = 0) : x = 0 ∨ x = 1 / 2 := by
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h
  have h2 : (n : ℝ) = 2 * x := by
    apply (mul_right_cancel₀ Real.pi_ne_zero)
    calc
      (n : ℝ) * Real.pi = 2 * Real.pi * x := hn
      _ = (2 * x) * Real.pi := by ring
  have hn0 : 0 ≤ n := by exact_mod_cast (show 0 ≤ (n : ℝ) by linarith [hx.1])
  have hn2 : n < 2 := by exact_mod_cast (show (n : ℝ) < 2 by linarith [hx.2])
  have hn01 : n = 0 ∨ n = 1 := by omega
  rcases hn01 with rfl | rfl
  · left
    norm_num at h2
    linarith
  · right
    norm_num at h2
    linarith

private theorem half_turn_angle : 2 * Real.pi * (1 / 2) = Real.pi := by ring

theorem texture_southPole_unique {x y : ℝ} (hx : 0 ≤ x ∧ x < 1) (hy : 0 ≤ y ∧ y < 1) :
    (normalizedTexture x y 0 = 0 ∧ normalizedTexture x y 1 = 0 ∧
      normalizedTexture x y 2 = -1) ↔ x = 1 / 2 ∧ y = 1 / 2 := by
  have hp : 0 < Real.sqrt (textureNormSq x y) := Real.sqrt_pos.2
    (zero_lt_one.trans_le (textureNormSq_one_le _ _))
  constructor
  · rintro ⟨h0,h1,h2⟩
    have hxs : Real.sin (2 * Real.pi * x) = 0 := by
      simpa [normalizedTexture, texture, div_eq_zero_iff, hp.ne'] using h0
    have hys : Real.sin (2 * Real.pi * y) = 0 := by
      simpa [normalizedTexture, texture, div_eq_zero_iff, hp.ne'] using h1
    have hneg : texture x y 2 < 0 := by
      have h := (div_eq_iff hp.ne').mp h2
      linarith
    change 1 + Real.cos (2 * Real.pi * x) + Real.cos (2 * Real.pi * y) < 0 at hneg
    rcases half_of_sin_zero hx hxs with rfl | rfl <;>
      rcases half_of_sin_zero hy hys with rfl | rfl <;>
      simp only [mul_zero, Real.cos_zero, half_turn_angle, Real.cos_pi] at hneg
    all_goals first | exact ⟨rfl,rfl⟩ | norm_num at hneg
  · rintro ⟨rfl,rfl⟩
    have hq : textureNormSq (1 / 2) (1 / 2) = 1 := by
      rw [textureNormSq_eq, half_turn_angle, Real.cos_pi]
      ring
    change Real.sin (2 * Real.pi * (1/2)) / √(textureNormSq (1/2) (1/2)) = 0 ∧
      Real.sin (2 * Real.pi * (1/2)) / √(textureNormSq (1/2) (1/2)) = 0 ∧
      (1 + Real.cos (2 * Real.pi * (1/2)) + Real.cos (2 * Real.pi * (1/2))) /
        √(textureNormSq (1/2) (1/2)) = -1
    rw [hq, Real.sqrt_one, half_turn_angle, Real.sin_pi, Real.cos_pi]
    norm_num

theorem texture_periodic (x y : ℝ) (m n : ℤ) :
    texture (x + m) (y + n) = texture x y := by
  have h (t : ℝ) (k : ℤ) : 2 * Real.pi * (t + k) =
      2 * Real.pi * t + k * (2 * Real.pi) := by ring
  simp [texture, h, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]

theorem normalizedTexture_periodic (x y : ℝ) (m n : ℤ) :
    normalizedTexture (x + m) (y + n) = normalizedTexture x y := by
  funext i
  simp [normalizedTexture, textureNormSq, texture_periodic]

theorem normalizedTexture_south_first_coordinate_regular :
    HasDerivAt (fun x => normalizedTexture x (1 / 2) 0) (-2 * Real.pi) (1 / 2) := by
  have ha : HasDerivAt (fun x : ℝ => 2 * Real.pi * x) (2 * Real.pi) (1 / 2) := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id (1 / 2 : ℝ)).const_mul (2 * Real.pi)
  have hs : HasDerivAt (fun x : ℝ => Real.sin (2 * Real.pi * x))
      (-2 * Real.pi) (1 / 2) := by
    convert ha.sin using 1
    rw [half_turn_angle, Real.cos_pi]
    ring
  have he : (fun x => normalizedTexture x (1 / 2) 0) = fun x => Real.sin (2 * Real.pi * x) := by
    funext x
    change Real.sin (2 * Real.pi * x) / √(textureNormSq x (1/2)) = _
    rw [textureNormSq_eq, half_turn_angle, Real.cos_pi]
    simp
  rw [he]
  exact hs

theorem normalizedTexture_swap (x y : ℝ) :
    normalizedTexture x y 0 = normalizedTexture y x 1 := by
  have hq : textureNormSq x y = textureNormSq y x := by
    rw [textureNormSq_eq, textureNormSq_eq]
    ring
  simp [normalizedTexture, texture, hq]

theorem normalizedTexture_south_second_coordinate_regular :
    HasDerivAt (fun y => normalizedTexture (1 / 2) y 1) (-2 * Real.pi) (1 / 2) := by
  simpa only [← normalizedTexture_swap _ _] using normalizedTexture_south_first_coordinate_regular

def southPoleJacobian : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => if j = 0 then
    deriv (fun x => normalizedTexture x (1 / 2) i.castSucc) (1 / 2)
    else deriv (fun y => normalizedTexture (1 / 2) y i.castSucc) (1 / 2)

theorem southPoleJacobian_eq :
    southPoleJacobian = !![-2*Real.pi, 0; 0, -2*Real.pi] := by
  have hconst (y : ℝ) : normalizedTexture (1 / 2) y 0 = 0 := by
    change Real.sin (2 * Real.pi * (1/2)) / _ = _
    rw [half_turn_angle, Real.sin_pi, zero_div]
  have hconst' (x : ℝ) : normalizedTexture x (1 / 2) 1 = 0 := by
    rw [← normalizedTexture_swap]
    exact hconst x
  ext i j
  fin_cases i <;> fin_cases j
  · exact normalizedTexture_south_first_coordinate_regular.deriv
  · change deriv (fun y => normalizedTexture (1/2) y 0) (1/2) = 0
    simp only [hconst, deriv_const]
  · change deriv (fun x => normalizedTexture x (1/2) 1) (1/2) = 0
    simp only [hconst', deriv_const]
  · exact normalizedTexture_south_second_coordinate_regular.deriv

theorem southPoleJacobian_det_pos : 0 < southPoleJacobian.det := by
  rw [southPoleJacobian_eq, Matrix.det_fin_two]
  simp

section Connection

variable {R : Type*} [Ring R]

def commutator (a b : R) : R := a*b-b*a

theorem projector_mul_tangent_mul_eq_zero {p t : R} (hp : p*p = p)
    (ht : t*p+p*t = t) : p*t*p = 0 := by
  have h := congrArg (fun a => a*p) ht
  simp only [add_mul, mul_assoc, hp] at h
  simpa only [mul_assoc] using add_left_cancel (h.trans (add_zero _).symm)

theorem projector_connection_parallel {p t : R} (hp : p*p = p)
    (ht : t*p+p*t = t) : t + commutator (commutator p t) p = 0 := by
  have h0 := projector_mul_tangent_mul_eq_zero hp ht
  calc
    _ = t - (t*p+p*t) := by
      simp only [commutator, sub_mul, mul_sub, mul_assoc, hp,
        show p * (t * p) = 0 by simpa only [mul_assoc] using h0,
        show p * (p * t) = p*t by rw [← mul_assoc,hp]]
      abel
    _ = 0 := by rw [ht,sub_self]

end Connection

theorem pauli_smul (s x y z : ℂ) :
    pauli (s*x) (s*y) (s*z) = s • pauli x y z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauli] <;> ring

theorem pauli_add (x y z a b c : ℂ) :
    pauli (x+a) (y+b) (z+c) = pauli x y z + pauli a b c := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauli] <;> ring

/-- The derivative of the normalization in the direction of the texture
drops out of the connection commutator. -/
theorem normalizedPauli_connection (s t x y z a b c : ℂ) :
    commutator ((1/2 : ℂ) • (1 + pauli (s*x) (s*y) (s*z)))
      ((1/2 : ℂ) • pauli (s*a+t*x) (s*b+t*y) (s*c+t*z)) =
    (Complex.I*s^2/2) • pauli (y*c-z*b) (z*a-x*c) (x*b-y*a) := by
  rw [pauli_add, pauli_smul, pauli_smul, pauli_smul]
  simp only [commutator, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul,
    mul_one, smul_add, smul_smul]
  have h := pauli_commutator x y z a b c
  ext i j
  have hij := congrArg (fun M : MagneticMatrix => M i j) h
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hij
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination (s^2/4) * hij

end PeriodicAcoustic.Remark030
