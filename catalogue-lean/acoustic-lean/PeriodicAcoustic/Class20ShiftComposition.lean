import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Translation in momentum is the sole source of the commutator
of two scalar shift arrays. -/

noncomputable section

open scoped BigOperators

namespace PeriodicAcoustic.Class20

variable {Γ E : Type*} [AddCommGroup Γ] [DecidableEq Γ] [AddCommGroup E]

/-- Exact coefficient of a product of finite shift arrays. -/
def localShiftProduct (S T : Finset Γ) (step : Γ → E)
    (A B : E → Γ → ℂ) (z : E) (k : Γ) : ℂ :=
  ∑ g ∈ S, ∑ j ∈ T,
    if g+j = k then A z g*B (z-step g) j else 0

/-- The commutator coefficient is a sum of first differences of the
symbols along the participating momentum hops. -/
theorem localShiftProduct_sub_reverse (S T : Finset Γ) (step : Γ → E)
    (A B : E → Γ → ℂ) (z : E) (k : Γ) :
    localShiftProduct S T step A B z k-localShiftProduct T S step B A z k =
      ∑ g ∈ S, ∑ j ∈ T, if g+j = k then
        A z g*(B (z-step g) j-B z j)-B z j*(A (z-step j) g-A z g) else 0 := by
  unfold localShiftProduct
  rw [show (∑ j ∈ T, ∑ g ∈ S, if j+g = k then B z j*A (z-step j) g else 0) =
      (∑ g ∈ S, ∑ j ∈ T, if j+g = k then B z j*A (z-step j) g else 0)
    from Finset.sum_comm]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun g _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [add_comm j g]
  split
  · ring
  · simp

/-- A derivative bound for each first difference cancels the
semiclassical denominator in a commutator. -/
theorem norm_localShiftProduct_sub_reverse_div_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (S T : Finset Γ) (gStep : Γ → H)
    (A B : H → Γ → ℂ) (z : H) (k : Γ) {h : ℝ} (hh : 0 < h)
    (L₁ L₂ : Γ → ℝ)
    (hA : ∀ g ∈ S, ∀ j ∈ T, ‖A (z-h • gStep j) g-A z g‖ ≤ h*(‖gStep j‖*L₁ g))
    (hB : ∀ g ∈ S, ∀ j ∈ T, ‖B (z-h • gStep g) j-B z j‖ ≤ h*(‖gStep g‖*L₂ j)) :
    ‖(localShiftProduct S T (fun g => h • gStep g) A B z k-
      localShiftProduct T S (fun g => h • gStep g) B A z k)/(h : ℂ)‖ ≤
      ∑ g ∈ S, ∑ j ∈ T, if g+j = k then
        ‖A z g‖*(‖gStep g‖*L₂ j)+‖B z j‖*(‖gStep j‖*L₁ g) else 0 := by
  rw [localShiftProduct_sub_reverse,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh,
    div_le_iff₀ hh,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun g hg => ?_
  rw [Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun j hj => ?_
  split
  · calc
      _ ≤ ‖A z g‖*‖B (z-h • gStep g) j-B z j‖+
          ‖B z j‖*‖A (z-h • gStep j) g-A z g‖ := by
        rw [← norm_mul,← norm_mul]
        exact norm_sub_le _ _
      _ ≤ ‖A z g‖*(h*(‖gStep g‖*L₂ j))+‖B z j‖*(h*(‖gStep j‖*L₁ g)) :=
        add_le_add (mul_le_mul_of_nonneg_left (hB g hg j hj) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (hA g hg j hj) (norm_nonneg _))
      _ = _ := by ring
  · simp

end PeriodicAcoustic.Class20
