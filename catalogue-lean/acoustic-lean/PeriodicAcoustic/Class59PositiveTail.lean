import PeriodicAcoustic.Class59PhysicalGapAssembly
import PeriodicAcoustic.Class59AxialForce
import PeriodicAcoustic.Class59SignedMomentum
import PeriodicAcoustic.Class48HalfShiftWeightedMass

/-! The signed baseline outside the retained eight rows splits exactly
into the last two entries of G and the positive exterior tail. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class59

def axialTailTerm (f : CellL2) (n : ℤ) : ℝ :=
  (1/25 : ℝ) * |axialMomentumReal n| * ‖axialL2Projection n f‖ ^ 2

def axialExteriorTail (width : ℤ) (f : CellL2) : ℝ :=
  ∑' n : ℤ, if n < -width ∨ width ≤ n then axialTailTerm f n else 0

theorem axialTailTerm_nonneg (f : CellL2) (n : ℤ) : 0 ≤ axialTailTerm f n := by
  unfold axialTailTerm
  positivity

/-- A physical graph vector has summable absolute first-momentum mass on
the axial rows. -/
theorem summable_axialTailTerm (u : formGraph 0) :
    Summable (axialTailTerm (formGraphValue 0 u)) := by
  have h := (Class48.hasSum_halfShiftAxialLabelWeightedMass u).summable.mul_left
    ((1/25 : ℝ) / (2*Real.pi))
  apply h.congr
  intro n
  have he : Class48.halfShiftRowMomentum n = (2*Real.pi)*axialMomentumReal n := by
    unfold Class48.halfShiftRowMomentum axialMomentumReal
    ring
  rw [he, abs_mul, abs_of_pos (by positivity : 0 < (2 : ℝ)*Real.pi)]
  unfold axialTailTerm
  field_simp [Real.pi_ne_zero]

private theorem axialExteriorTail_summable {f : CellL2} (h : Summable (axialTailTerm f)) (width : ℤ) :
    Summable (fun n => if n < -width ∨ width ≤ n then axialTailTerm f n else 0) := by
  apply h.of_nonneg_of_le
  · intro n
    split <;> simp [axialTailTerm_nonneg]
  · intro n
    split <;> simp [axialTailTerm_nonneg]

theorem axialExteriorTail_nonneg (width : ℤ) (f : CellL2) :
    0 ≤ axialExteriorTail width f := by
  apply tsum_nonneg
  intro n
  split <;> simp [axialTailTerm_nonneg]

theorem axialTailTerm_le_exterior {f : CellL2} (h : Summable (axialTailTerm f))
    (width n : ℤ) (hn : n < -width ∨ width ≤ n) :
    axialTailTerm f n ≤ axialExteriorTail width f := by
  unfold axialExteriorTail
  have he := (axialExteriorTail_summable h width).le_tsum n (fun r _ => by
    split <;> simp [axialTailTerm_nonneg])
  simpa only [ite_eq_left hn] using he

theorem axialExteriorTail_split (f : CellL2) (hf : Summable (axialTailTerm f)) :
    axialExteriorTail 4 f = axialExteriorTail 6 f +
      (gap 4 : ℝ) * axialPairNorm f 4 ^ 2 + (gap 5 : ℝ) * axialPairNorm f 5 ^ 2 := by
  let F : Finset ℤ := {-6,-5,4,5}
  have hs (n : ℤ) :
      (if n < -4 ∨ 4 ≤ n then axialTailTerm f n else 0) =
      (if n < -6 ∨ 6 ≤ n then axialTailTerm f n else 0) +
        (if n ∈ F then axialTailTerm f n else 0) := by
    have he : n ∈ F ↔ (n < -4 ∨ 4 ≤ n) ∧ ¬ (n < -6 ∨ 6 ≤ n) := by
      simp [F]
      omega
    by_cases h₆ : n < -6 ∨ 6 ≤ n
    · have h₄ : n < -4 ∨ 4 ≤ n := by omega
      have hn : n ∉ F := fun h => (he.mp h).2 h₆
      simp [h₄, h₆, hn]
    · by_cases h₄ : n < -4 ∨ 4 ≤ n
      · simp [h₄, h₆, he.mpr ⟨h₄,h₆⟩]
      · have hn : n ∉ F := fun h => h₄ (he.mp h).1
        simp [h₄, h₆, hn]
  have hF : Summable (fun n => if n ∈ F then axialTailTerm f n else 0) := by
    apply hf.of_nonneg_of_le
    · intro n; split <;> simp [axialTailTerm_nonneg]
    · intro n; split <;> simp [axialTailTerm_nonneg]
  unfold axialExteriorTail
  simp_rw [hs]
  rw [(axialExteriorTail_summable hf 6).tsum_add hF]
  have hsum : (∑' n : ℤ, if n ∈ F then axialTailTerm f n else 0) = ∑ n ∈ F, axialTailTerm f n := by
    classical
    calc
      _ = (∑' n : ℤ, (↑F : Set ℤ).indicator (axialTailTerm f) n) := by
        apply tsum_congr
        intro n
        by_cases hn : n ∈ F <;> simp [Set.indicator, hn]
      _ = _ := by rw [← tsum_subtype, tsum_fintype, Finset.sum_finset_coe]
  rw [hsum, show gap 4 = 9/50 by decide +kernel, show gap 5 = 11/50 by decide +kernel]
  norm_num [F, axialTailTerm, axialMomentumReal, axialPairNorm_sq]
  ring

/-- The retained four gap weights and the exterior baseline together
supply the full six-pair signed gap and its positive exterior. -/
theorem retainedGapForm_add_tail (f : CellL2) (hf : Summable (axialTailTerm f)) :
    retainedGapForm (retainedPhysicalFourier f) + axialExteriorTail 4 f =
      gapForm (axialPairNorm f) + axialExteriorTail 6 f := by
  rw [axialExteriorTail_split f hf]
  unfold gapForm retainedGapForm
  rw [Fin.sum_univ_add (a := 4) (b := 2)]
  simp only [retainedPhysicalFourier_pair_norm, Fin.sum_univ_two]
  change _ =
    (∑ i : Fin 4, (gap (i.castAdd 2) : ℝ) * axialPairNorm f (i.castAdd 2)^2) +
      ((gap 4 : ℝ) * axialPairNorm f 4^2 + (gap 5 : ℝ) * axialPairNorm f 5^2) +
      axialExteriorTail 6 f
  ring

end PeriodicAcoustic.Class59
