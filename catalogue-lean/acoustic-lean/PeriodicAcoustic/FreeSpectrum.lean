import PeriodicAcoustic.FreeFibre
import Mathlib.Topology.Algebra.Module.Cardinality

/-! Every open set of real phases contains a phase omitting any prescribed
energy of the identity tensor. We prove the stronger countability statement
on each line parallel to the first coordinate axis. -/

noncomputable section

open Set

namespace PeriodicAcoustic

/-- Fix the transverse coordinates of the phase. An energy of the identity
fibre occurs at most countably many times as the first coordinate varies. -/
theorem identity_slice_countable (q : Phase) (E : ℝ) :
    {t : ℝ | Present identityField (Function.update q 0 t) E}.Countable := by
  let offset (n : Index) : ℝ := 2 * Real.pi * (n 0 : ℝ)
  let rad (n : Index) : ℝ := E - momentum q n 1 ^ 2 - momentum q n 2 ^ 2
  let upper (n : Index) := -offset n + Real.sqrt (rad n)
  let lower (n : Index) := -offset n - Real.sqrt (rad n)
  apply ((countable_range upper).union (countable_range lower)).mono
  intro t ht
  obtain ⟨n, hn⟩ := (identity_present_iff _ E).mp ht
  have h₁ : Function.update q (0 : Fin 3) t 1 = q 1 :=
    Function.update_of_ne (by decide) _ _
  have h₂ : Function.update q (0 : Fin 3) t 2 = q 2 :=
    Function.update_of_ne (by decide) _ _
  simp only [modeWeight, Fin.sum_univ_three, momentum, Function.update_self, h₁, h₂] at hn
  have hs : rad n = (offset n + t) ^ 2 := by
    dsimp [rad, offset, momentum]
    linarith
  have hroot : Real.sqrt (rad n) = |offset n + t| := by
    rw [hs, Real.sqrt_sq_eq_abs]
  by_cases h : 0 ≤ offset n + t
  · left
    refine ⟨n, ?_⟩
    dsimp only [upper]
    rw [hroot, abs_of_nonneg h]
    ring
  · right
    refine ⟨n, ?_⟩
    dsimp only [lower]
    rw [hroot, abs_of_neg (lt_of_not_ge h)]
    ring

/-- Any nonempty open set in the three-dimensional real phase space admits
a phase whose identity fibre omits the prescribed energy. -/
theorem identity_omitted_in_open (E : ℝ) (U : Set Phase)
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ k ∈ U, ¬ Present identityField k E := by
  obtain ⟨q, hq⟩ := hne
  let slice : ℝ → Phase := fun t => Function.update q 0 t
  have hc : Continuous slice := continuous_const.update 0 continuous_id
  have hmem : q 0 ∈ slice ⁻¹' U := by simpa [slice] using hq
  obtain ⟨t, ht, hex⟩ := dense_iff_inter_open.mp
    ((identity_slice_countable q E).dense_compl ℝ) (slice ⁻¹' U) (hU.preimage hc) ⟨_, hmem⟩
  exact ⟨slice t, ht, hex⟩

theorem identity_noFlatOn_univ : NoFlatOn identityField Set.univ := by
  intro E _
  obtain ⟨k, _, hk⟩ := identity_omitted_in_open E Set.univ isOpen_univ univ_nonempty
  exact ⟨k, hk⟩

end PeriodicAcoustic
