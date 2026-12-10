import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Banach

/-! Real-part coercivity yields a bounded inverse on a complex Hilbert
space, including for operators with no self-adjointness assumption. -/

noncomputable section

open scoped InnerProductSpace

namespace PeriodicAcoustic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def ComplexCoercive (T : H →L[ℂ] H) (c : ℝ) : Prop :=
  ∀ v, c * ‖v‖^2 ≤ (inner ℂ v (T v)).re

namespace ComplexCoercive

variable {T : H →L[ℂ] H} {c : ℝ}

theorem bounded_below (hT : ComplexCoercive T c) (v : H) : c * ‖v‖ ≤ ‖T v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  · apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hv)
    calc
      ‖v‖ * (c * ‖v‖) = c * ‖v‖^2 := by ring
      _ ≤ (inner ℂ v (T v)).re := hT v
      _ ≤ ‖v‖ * ‖T v‖ := re_inner_le_norm (𝕜 := ℂ) _ _

theorem inverse_bound (hT : ComplexCoercive T c) (hc : 0 < c) (v : H) :
    ‖v‖ ≤ c⁻¹ * ‖T v‖ := by
  rw [← inv_mul_le_iff₀ (inv_pos.mpr hc), inv_inv]
  exact hT.bounded_below v

theorem antilipschitz (hT : ComplexCoercive T c) (hc : 0 < c) :
    AntilipschitzWith c⁻¹.toNNReal T := by
  apply T.antilipschitz_of_bound
  intro v
  simpa only [Real.coe_toNNReal _ (inv_pos.mpr hc).le] using hT.inverse_bound hc v

variable [CompleteSpace H]

theorem isClosed_range (hT : ComplexCoercive T c) (hc : 0 < c) :
    IsClosed (T.range : Set H) :=
  (hT.antilipschitz hc).isClosed_range T.uniformContinuous

theorem range_eq_top (hT : ComplexCoercive T c) (hc : 0 < c) : T.range = ⊤ := by
  have ho : T.rangeᗮ = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro v hv
    have hh : inner ℂ v (T v) = 0 := (T.range.mem_orthogonal' v).mp hv _ ⟨v, rfl⟩
    have hz := hT v
    rw [hh, Complex.zero_re] at hz
    by_contra hne
    exact (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hne))).not_ge hz
  have ht := T.range.topologicalClosure_eq_top_iff.mpr ho
  rwa [(hT.isClosed_range hc).submodule_topologicalClosure_eq] at ht

theorem bijective (hT : ComplexCoercive T c) (hc : 0 < c) : Function.Bijective T :=
  ⟨(hT.antilipschitz hc).injective, LinearMap.range_eq_top.mp (hT.range_eq_top hc)⟩

/-- The original bounded operator promoted to a continuously invertible map. -/
def equiv (hT : ComplexCoercive T c) (hc : 0 < c) : H ≃L[ℂ] H :=
  ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr (hT.bijective hc).1)
    (hT.range_eq_top hc)

@[simp] theorem equiv_apply (hT : ComplexCoercive T c) (hc : 0 < c) (v : H) :
    hT.equiv hc v = T v := rfl

theorem norm_inverse_le (hT : ComplexCoercive T c) (hc : 0 < c) :
    ‖(hT.equiv hc).symm.toContinuousLinearMap‖ ≤ c⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_pos.mpr hc).le
  intro v
  change ‖(hT.equiv hc).symm v‖ ≤ c⁻¹ * ‖v‖
  have h := hT.inverse_bound hc ((hT.equiv hc).symm v)
  change ‖(hT.equiv hc).symm v‖ ≤ c⁻¹ * ‖(hT.equiv hc) ((hT.equiv hc).symm v)‖ at h
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using h

end ComplexCoercive
end PeriodicAcoustic
