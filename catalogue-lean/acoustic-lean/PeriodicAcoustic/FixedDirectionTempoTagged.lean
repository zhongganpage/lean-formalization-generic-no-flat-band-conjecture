import PeriodicAcoustic.Class20ShiftComposition
import PeriodicAcoustic.Class24ShiftedCommutator

/-! Keeping the independent fast and winding labels in the physical
shift algebra prevents aliasing from moving a carried term to tag zero. -/

open scoped BigOperators

namespace PeriodicAcoustic

open Class20 Class24

private theorem fixedDirection_product_nonmatching_tag
    {Γ E T : Type*} [AddCommGroup Γ] [DecidableEq Γ] [AddCommGroup E] [AddCommGroup T]
    (τ : Γ →+ T) (S V : Finset Γ) (step : Γ → E) (A B : E → Γ → ℂ) (z : E) (g : Γ)
    (a b : T) (hS : ∀ p ∈ S, τ p = a) (hV : ∀ q ∈ V, τ q = b) (hg : τ g ≠ a + b) :
    localShiftProduct S V step A B z g = 0 := by
  unfold localShiftProduct
  refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq => ?_
  have hneq : p + q ≠ g := by
    intro h
    apply hg
    rw [← h, map_add, hS p hp, hV q hq]
  simp [hneq]

/-- Both products of a weak zero-tag symbol with a carried symbol keep
the whole carried tag. Instantiate the tag group with the two fast labels
and the two winding coordinates before evaluating the physical shifts. -/
theorem fixedDirection_shiftProducts_keepTag
    {Γ E T : Type*} [AddCommGroup Γ] [DecidableEq Γ] [AddCommGroup E] [AddCommGroup T]
    (τ : Γ →+ T) (S V : Finset Γ) (step : Γ → E) (weak carried : E → Γ → ℂ) (z : E)
    (g : Γ) (tag : T) (hWeak : ∀ p ∈ S, τ p = 0)
    (hCarry : ∀ q ∈ V, τ q = tag) (hg : τ g ≠ tag) :
    localShiftProduct S V step weak carried z g = 0 ∧
      localShiftProduct V S step carried weak z g = 0 := by
  constructor
  · exact fixedDirection_product_nonmatching_tag τ S V step weak carried z g 0 tag hWeak hCarry
      (by simpa only [zero_add] using hg)
  · exact fixedDirection_product_nonmatching_tag τ V S step carried weak z g tag 0 hCarry hWeak
      (by simpa only [add_zero] using hg)

/-- The translated weak symbol sees the fast tag with its fixed derivative
reserve. The derivative of the moving symbol sees only the weak shift.
Consequently the broad tag term in one bracket has no factor of the depth. -/
theorem fixedDirection_norm_taggedCommutatorPair
    {Γ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ) (hh : 0 < h) (step : Γ → E) (weak carried : E → Γ → ℂ) (z : E) (p q : Γ)
    (C L d u : ℝ) (n : ℕ) (hC : 0 ≤ C) (hd : 0 ≤ d)
    (hWeak : ‖weak z p‖ ≤ C) (hCarry : ‖carried z q‖ ≤ u)
    (hWeakStep : ‖step p‖ ≤ 1) (hCarryStep : ‖step q‖ ≤ L + (n : ℝ) * d)
    (hWeakDiff : ‖weak (z - h • step q) p - weak z p‖ ≤ h * C * ‖step q‖)
    (hCarryDiff : ‖carried (z - h • step p) q - carried z q‖ ≤
      h * ((n : ℝ) * d * u) * ‖step p‖) :
    ‖shiftedCommutatorPair h step weak carried z p q‖ ≤ (C * L + (n : ℝ) * (2 * C * d)) * u := by
  have hu : 0 ≤ u := (norm_nonneg _).trans hCarry
  refine (norm_shiftedCommutatorPair_le h hh step weak carried z p q C u C
    ((n : ℝ) * d * u) hWeak hCarry hWeakDiff hCarryDiff).trans ?_
  calc
    _ ≤ C * ((n : ℝ) * d * u) * 1 + u * C * (L + (n : ℝ) * d) :=
      add_le_add (mul_le_mul_of_nonneg_left hWeakStep (by positivity))
        (mul_le_mul_of_nonneg_left hCarryStep (by positivity))
    _ = _ := by ring

end PeriodicAcoustic
