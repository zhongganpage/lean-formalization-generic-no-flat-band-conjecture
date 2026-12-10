import PeriodicAcoustic.Class49TransverseForm

/-! The antiperiodic free derivative contributes the first transverse
energy to the even block in Class 50. -/

noncomputable section

open UnitAddTorus

namespace PeriodicAcoustic.Class50

attribute [local instance] circleHaarMeasureSpace

/-- At phase π in a fixed direction, every Fourier momentum in that
direction has squared magnitude at least π². -/
theorem antiperiodic_grad_norm_sq_lower (k : Phase) (j : Fin 3) (hk : k j = Real.pi)
    (u : FormVector k) : Real.pi^2*‖u.val‖^2 ≤ ‖u.grad j‖^2 := by
  have hv := (Class49.Transverse.sq_sum u.val).mul_left (Real.pi^2)
  have hg := Class49.Transverse.sq_sum (u.grad j)
  rw [← hv.tsum_eq,← hg.tsum_eq]
  refine hv.summable.tsum_le_tsum (fun n => ?_) hg.summable
  simp only [u.grad_coeff,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,momentum,hk]
  have hi : (1 : ℤ) ≤ (2*n j+1)^2 := by
    have hp := sq_pos_of_ne_zero (show (2*n j+1 : ℤ) ≠ 0 by omega)
    omega
  have hcast : (1 : ℝ) ≤ (2*(n j : ℝ)+1)^2 := by exact_mod_cast hi
  rw [show (2*Real.pi*(n j : ℝ)+Real.pi)^2 = Real.pi^2*(2*(n j : ℝ)+1)^2 by ring]
  exact mul_le_mul_of_nonneg_right
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hcast (sq_nonneg Real.pi))
    (sq_nonneg _)

/-- The first transverse kinetic contribution in the Class 50 even sector. -/
theorem firstTransverse_free_lower (k : Phase) (hk : k 1 = Real.pi) (u : FormVector k) :
    Real.pi^2*‖u.val‖^2 ≤ ‖u.grad 1‖^2 :=
  antiperiodic_grad_norm_sq_lower k 1 hk u

end PeriodicAcoustic.Class50
