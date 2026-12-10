import PeriodicAcoustic.Class69MarkedModulus
import PeriodicAcoustic.Class69PhysicalTransverseMetric

/-! Exact Liouville slice metric and its changing rectangular modulus
under independently varying axial weights. -/

noncomputable section

open scoped Matrix

namespace PeriodicAcoustic.Class69

def liouvilleTransverseBlock (b₁ b₂ d u v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![b₁+b₂*(d+v), b₁+b₂*(d-u)]

/-- Inverting the actual transverse coefficient gives a product metric
after a positive conformal rescaling. -/
theorem liouvilleTransverseBlock_inverse_conformal
    (b₁ b₂ d u v : ℝ) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hu : u < d) (hv : 0 < d+v) :
    let s := d+b₁/b₂
    ∃ k : ℝ, 0 < k ∧
      k • (liouvilleTransverseBlock b₁ b₂ d u v)⁻¹ = Matrix.diagonal ![s-u,s+v] := by
  let s := d+b₁/b₂
  let a := s-u
  let b := s+v
  have hrat : 0 < b₁/b₂ := div_pos hb₁ hb₂
  have ha : 0 < a := by dsimp [a,s]; linarith
  have hb : 0 < b := by dsimp [b,s]; linarith
  have hFirst : b₁+b₂*(d+v) = b₂*b := by
    dsimp [b,s]
    field_simp [hb₂.ne']
    ring
  have hSecond : b₁+b₂*(d-u) = b₂*a := by
    dsimp [a,s]
    field_simp [hb₂.ne']
    ring
  have hInv : (liouvilleTransverseBlock b₁ b₂ d u v)⁻¹ =
      Matrix.diagonal ![(b₂*b)⁻¹,(b₂*a)⁻¹] := by
    apply Matrix.inv_eq_right_inv
    rw [liouvilleTransverseBlock,hFirst,hSecond,Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j
    · exact mul_inv_cancel₀ (mul_pos hb₂ hb).ne'
    · rfl
    · rfl
    · exact mul_inv_cancel₀ (mul_pos hb₂ ha).ne'
  refine ⟨b₂*a*b,mul_pos (mul_pos hb₂ ha) hb,?_⟩
  rw [hInv]
  ext i j
  fin_cases i <;> fin_cases j
  · change b₂*a*b*(b₂*b)⁻¹ = a
    rw [show b₂*a*b = a*(b₂*b) by ring,mul_assoc,mul_inv_cancel₀ (mul_pos hb₂ hb).ne',mul_one]
  · simp
  · simp
  · change b₂*a*b*(b₂*a)⁻¹ = b
    rw [mul_comm (b₂*a) b,mul_assoc,mul_inv_cancel₀ (mul_pos hb₂ ha).ne',mul_one]

/-- A nonconstant positive axial weight ratio produces two distinct
marked moduli for the corresponding Liouville product slices. -/
theorem exists_distinct_liouville_slice_moduli
    (b₁ b₂ u v : ℝ → ℝ) (d : ℝ) (hu : Continuous u) (hv : Continuous v)
    (hupos : ∀ x, 0 < u x) (hvpos : ∀ y, 0 < v y)
    (hFloor : ∀ x, u x < d) (hb₁ : ∀ t, 0 < b₁ t) (hb₂ : ∀ t, 0 < b₂ t)
    (hchange : ∃ t₁ t₂, b₁ t₁/b₂ t₁ ≠ b₁ t₂/b₂ t₂) :
    ∃ t₁ t₂, liouvilleMarkedModulus u v (d+b₁ t₁/b₂ t₁) ≠
      liouvilleMarkedModulus u v (d+b₁ t₂/b₂ t₂) := by
  obtain ⟨t₁,t₂,h⟩ := hchange
  let s (t : ℝ) := d+b₁ t/b₂ t
  have hS (t : ℝ) (x : ℝ) : u x < s t :=
    (hFloor x).trans (by dsimp [s]; exact lt_add_of_pos_right _ (div_pos (hb₁ t) (hb₂ t)))
  have hpos (t : ℝ) : 0 < s t := (hupos 0).trans (hS t 0)
  have hne : s t₁ ≠ s t₂ := fun hh => h (add_left_cancel hh)
  refine ⟨t₁,t₂,?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (liouvilleMarkedModulus_strict_decrease u v hu hv hupos hvpos
      (hpos t₁) hlt (hS t₁)).ne'
  · exact (liouvilleMarkedModulus_strict_decrease u v hu hv hupos hvpos
      (hpos t₂) hgt (hS t₂)).ne

end PeriodicAcoustic.Class69

