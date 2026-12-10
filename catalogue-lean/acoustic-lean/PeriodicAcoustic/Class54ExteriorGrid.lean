import PeriodicAcoustic.Class54WideWindowData

/-! A uniform exterior margin from the exact quarter-phase arithmetic. -/

open UnitAddTorus

namespace PeriodicAcoustic.Class52.WideWindowRow

/-- Any positive diagonal detuning at a source upper endpoint is at
least one tick in the unscaled units, uniformly over the infinite lattice. -/
theorem detuning_ge_of_positive (r : WideWindowRow) (j : Index)
    (h : r.upper < rationalStencilDiagonal r.gamma1 r.gamma2 j) :
    (1/400 : ℚ) ≤ rationalStencilDiagonal r.gamma1 r.gamma2 j-r.upper := by
  let d := rationalStencilDiagonal r.gamma1 r.gamma2 j-r.upper
  let z : ℤ := 32*(j 0)^2+25*(8*j 1+(r.gamma1Quarter : ℤ))^2+
    25*(8*j 2+(r.gamma2Quarter : ℤ))^2-4*r.upperHundredth
  have hz : (400 : ℚ)*d = (z : ℚ) := r.diagonal_eighthInteger r.upperHundredth j
  have hd : 0 < d := sub_pos.mpr h
  have hzPos : (0 : ℚ) < (z : ℚ) := hz ▸ mul_pos (by norm_num) hd
  have hzInt : (0 : ℤ) < z := by exact_mod_cast hzPos
  have hzOne : (1 : ℚ) ≤ (z : ℚ) := by exact_mod_cast (show (1 : ℤ) ≤ z by omega)
  apply (div_le_iff₀ (by norm_num : (0 : ℚ) < 400)).mpr
  rw [mul_comm]
  exact hzOne.trans_eq hz.symm

theorem physical_detuning_ge_of_positive (r : WideWindowRow) (j : Index)
    (h : (r.upper : ℝ) < physicalStencilDiagonal r.gamma1 r.gamma2 j) :
    (1/400 : ℝ) ≤ physicalStencilDiagonal r.gamma1 r.gamma2 j-(r.upper : ℝ) := by
  rw [← rationalStencilDiagonal_cast] at h ⊢
  have hq : r.upper < rationalStencilDiagonal r.gamma1 r.gamma2 j := by exact_mod_cast h
  have hCast : ((1/400 : ℚ) : ℝ) ≤
      ((rationalStencilDiagonal r.gamma1 r.gamma2 j-r.upper : ℚ) : ℝ) := by
    exact_mod_cast r.detuning_ge_of_positive j hq
  push_cast at hCast
  exact hCast

/-- The literal wider support has this uniform lower diagonal floor
on every nonzero axial label outside the comparison. -/
theorem physical_lowerExterior_floor (r : WideWindowRow)
    (h₁ : 0 ≤ r.gamma1 ∧ r.gamma1 ≤ 1) (h₂ : 0 ≤ r.gamma2 ∧ r.gamma2 ≤ 1)
    (hu : r.upper ≤ 207/10) (j : Index) (hj : j 0 ≠ 0) (hnot : j ∉ r.lowerIndices) :
    (1/400 : ℝ) ≤ physicalStencilDiagonal r.gamma1 r.gamma2 j-(r.upper : ℝ) := by
  apply r.physical_detuning_ge_of_positive j
  apply lt_of_not_ge
  intro hdiag
  exact hnot (widePadded_complete _ _ _ _ _ h₁ h₂ hu j hj hdiag)

end PeriodicAcoustic.Class52.WideWindowRow
