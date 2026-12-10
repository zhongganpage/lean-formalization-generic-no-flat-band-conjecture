import PeriodicAcoustic.Class35AxialCover

/-! Exact phase bookkeeping for the short-cell characters of Class 35. -/

noncomputable section

open Set UnitAddTorus

namespace PeriodicAcoustic.Class35

open Class43

/-- Convert a short-cell Fourier label into its residue class in the long
cell, leaving the horizontal frequencies unchanged. -/
def shortCellLabel (m : ℕ) (j : Fin m) (n : Index) : Index :=
  Function.update n 0 ((m : ℤ) * n 0 + (j.val : ℤ))

theorem shortCellLabel_injective (m : ℕ) (j : Fin m) : Function.Injective (shortCellLabel m j) := by
  intro n p h
  have hm : (m : ℤ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt)
  funext i
  by_cases hi : i = 0
  · subst i
    have hn : (m : ℤ) * n 0 + (j.val : ℤ) = (m : ℤ) * p 0 + (j.val : ℤ) := by
      simpa only [shortCellLabel, Function.update_self] using congrFun h 0
    exact (mul_left_cancel₀ hm (add_right_cancel hn))
  · simpa only [shortCellLabel, Function.update_of_ne hi] using congrFun h i

theorem shortCellLabel_range (m : ℕ) (j : Fin m) :
    range (shortCellLabel m j) = {n : Index | n 0 % (m : ℤ) = (j.val : ℤ)} := by
  ext p
  have hj₀ : (0 : ℤ) ≤ (j.val : ℤ) := Int.natCast_nonneg _
  have hj : (j.val : ℤ) < (m : ℤ) := by exact_mod_cast j.isLt
  constructor
  · rintro ⟨n, rfl⟩
    change ((m : ℤ) * n 0 + (j.val : ℤ)) % (m : ℤ) = _
    rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt hj₀ hj]
  · intro hp
    refine ⟨Function.update p 0 (p 0 / (m : ℤ)), ?_⟩
    funext i
    by_cases hi : i = 0
    · subst i
      simp only [shortCellLabel, Function.update_self]
      change p 0 % (m : ℤ) = (j.val : ℤ) at hp
      rw [← hp, Int.mul_ediv_add_emod]
    · simp only [shortCellLabel, Function.update_of_ne hi]

/-- The short-cell phase with residue `j` has the rescaled axial parameter
and the transverse parameter shifted by `2πjc`. -/
def shortCellLinkedPhase (m : ℕ) (j : Fin m) (b c : Fin 2 → ℝ) (s : ℝ) : Phase :=
  linkedPhase (fun i => b i + 2 * Real.pi * (j.val : ℝ) * c i)
    (fun i => (m : ℝ) * c i) ((s + 2 * Real.pi * (j.val : ℝ)) / (m : ℝ))

theorem shortCellLinkedPhase_transverse (m : ℕ) (j : Fin m) (b c : Fin 2 → ℝ) (s : ℝ) (i : Fin 2) :
    shortCellLinkedPhase m j b c s i.succ = linkedPhase b c s i.succ := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt)
  simp only [shortCellLinkedPhase, linkedPhase, Fin.cases_succ]
  field_simp
  ring

theorem shortCellLabel_axial_momentum (m : ℕ) (j : Fin m) (b c : Fin 2 → ℝ) (s : ℝ) (n : Index) :
    momentum (linkedPhase b c s) (shortCellLabel m j n) 0 =
      (m : ℝ) * momentum (shortCellLinkedPhase m j b c s) n 0 := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt)
  simp only [momentum, shortCellLabel, Function.update_self, shortCellLinkedPhase,
    linkedPhase_zero_coordinate, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  field_simp
  ring

theorem shortCellLabel_transverse_momentum (m : ℕ) (j : Fin m) (b c : Fin 2 → ℝ)
    (s : ℝ) (n : Index) (i : Fin 2) :
    momentum (linkedPhase b c s) (shortCellLabel m j n) i.succ =
      momentum (shortCellLinkedPhase m j b c s) n i.succ := by
  simp only [momentum, shortCellLabel, Function.update_of_ne (Fin.succ_ne_zero i),
    shortCellLinkedPhase_transverse]

end PeriodicAcoustic.Class35
