import PeriodicAcoustic.CornerFreeShells
import PeriodicAcoustic.PeriodicRayleighAttainment

/-! Equality at the universal periodic Rayleigh bound is possible exactly
when a first-shell vector saturates the lower material inequality. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- The six periodic Fourier modes of free energy `4π²`. -/
def firstPeriodicShellModes : Finset Index :=
  (modeCube 3).filter (fun n => halfPeriodFreeLevel 0 n = 4)

theorem firstPeriodicShellModes_card : firstPeriodicShellModes.card = 6 := by
  decide +kernel

private theorem halfPeriodPhase_zero : halfPeriodPhase 0 = 0 := by
  ext j
  simp [halfPeriodPhase]

theorem mem_firstPeriodicShellModes_iff (n : Index) :
    n ∈ firstPeriodicShellModes ↔ modeWeight 0 n = 4*Real.pi^2 := by
  have hπ : 0 < Real.pi^2 := by positivity
  have hmode := halfPeriod_modeWeight 0 n
  rw [halfPeriodPhase_zero] at hmode
  constructor
  · intro h
    rw [hmode, (Finset.mem_filter.mp h).2]
    push_cast
    ring
  · intro hw
    have hc : n ∈ modeCube 3 := by
      by_contra hn
      have lb := outside_modeCube_floor 3 0 (fun j => by simp [Real.pi_pos.le]) n hn
      rw [hw] at lb
      nlinarith only [lb,hπ]
    refine Finset.mem_filter.mpr ⟨hc, ?_⟩
    have h₄ : Real.pi^2*(4 : ℝ) = 4*Real.pi^2 := mul_comm _ _
    exact_mod_cast mul_left_cancel₀ hπ.ne' (hmode.symm.trans (hw.trans h₄.symm))

private theorem periodic_kinetic_eq_iff_firstShell (u : FormVector 0)
    (hm : mFourierCoeff u.val 0 = 0) :
    kinetic 0 (mFourierCoeff u.val) = (4*Real.pi^2)*‖u.val‖^2 ↔
      ∀ n ∉ firstPeriodicShellModes, mFourierCoeff u.val n = 0 := by
  let f := mFourierCoeff u.val
  let G (n : Index) := (modeWeight 0 n - 4*Real.pi^2)*‖f n‖^2
  have hk := (gradient_parseval 0 u.val u.grad u.grad_coeff).summable
  have hmass := (hasSum_sq_mFourierCoeff u.val).summable.mul_left (4*Real.pi^2)
  have hG : Summable G := by
    simpa only [G, f, sub_mul] using hk.sub hmass
  have hG₀ (n : Index) : 0 ≤ G n := by
    by_cases hn : n = 0
    · simp [G, f, hn, hm]
    · exact mul_nonneg (sub_nonneg.mpr (periodic_mode_gap n hn)) (sq_nonneg _)
  have hsum : (∑' n, G n) = kinetic 0 f - (4*Real.pi^2)*‖u.val‖^2 := by
    have hk' : Summable (fun n => modeWeight 0 n * ‖f n‖^2) := hk
    have hm' : Summable (fun n => (4*Real.pi^2)*‖f n‖^2) := hmass
    simp only [G, sub_mul, hk'.tsum_sub hm', tsum_mul_left]
    change kinetic 0 f - (4*Real.pi^2)*mass f = _
    rw [show mass f = ‖u.val‖^2 from mass_eq_norm u.val]
  constructor
  · intro he n hn
    change kinetic 0 f = _ at he
    have hz : G n = 0 := by
      apply le_antisymm _ (hG₀ n)
      simpa only [Finset.sum_singleton, hsum, he, sub_self] using
        hG.sum_le_tsum {n} (fun j _ => hG₀ j)
    have hne : modeWeight 0 n ≠ 4*Real.pi^2 := fun h =>
      hn ((mem_firstPeriodicShellModes_iff n).mpr h)
    by_contra h
    exact (sq_pos_of_pos (norm_pos_iff.mpr h)).ne'
      ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne))
  · intro hs
    have hz (n : Index) : G n = 0 := by
      by_cases hn : n ∈ firstPeriodicShellModes
      · simp only [G, (mem_firstPeriodicShellModes_iff n).mp hn, sub_self, zero_mul]
      · simp [G, f, hs n hn]
    have h : (∑' n, G n) = 0 := by simp [hz]
    exact sub_eq_zero.mp (hsum ▸ h)

/-- Exact saturation criterion for the first positive periodic eigenvalue.
A minimizing vector must have support in the first free shell and meet the
lower material bound with equality. Conversely any such vector minimizes. -/
theorem periodicRayleighThreshold_eq_free_iff_firstShell_saturation
    (A : Field) {a : ℝ} (ha : 0 < a) (hA : BoundedField A) (hell : RealElliptic A a) :
    periodicRayleighThreshold A = 4*Real.pi^2*a ↔
      ∃ u : FormVector 0, u.val ≠ 0 ∧
        (∀ n ∉ firstPeriodicShellModes, mFourierCoeff u.val n = 0) ∧
        (weakForm A u u).re = a*kinetic 0 (mFourierCoeff u.val) := by
  constructor
  · intro h
    obtain ⟨u,hu,hm,hquot⟩ := periodicRayleighThreshold_attained A a ha hA hell
    have hmpos := sq_pos_of_pos (norm_pos_iff.mpr hu)
    have hform : (weakForm A u u).re = (4*Real.pi^2*a)*‖u.val‖^2 :=
      (div_eq_iff hmpos.ne').mp (hquot.trans h)
    have hkin := periodic_gap _ hm (hasSum_sq_mFourierCoeff u.val).summable
      (gradient_parseval 0 u.val u.grad u.grad_coeff).summable
    rw [mass_eq_norm] at hkin
    have hmin := weakForm_floor hA hell u
    have hkin' : kinetic 0 (mFourierCoeff u.val) = (4*Real.pi^2)*‖u.val‖^2 := by
      apply le_antisymm _ hkin
      apply le_of_mul_le_mul_left _ ha
      nlinarith only [hmin, hform]
    refine ⟨u, hu, (periodic_kinetic_eq_iff_firstShell u hm).mp hkin', ?_⟩
    rw [hform, hkin']
    ring
  · rintro ⟨u, hu, hs, he⟩
    have hm : mFourierCoeff u.val 0 = 0 := hs 0 (by decide +kernel)
    have hkin := (periodic_kinetic_eq_iff_firstShell u hm).mpr hs
    have hquot : (weakForm A u u).re / ‖u.val‖^2 = 4*Real.pi^2*a := by
      rw [he, hkin]
      apply (div_eq_iff (sq_pos_of_pos (norm_pos_iff.mpr hu)).ne').mpr
      ring
    exact le_antisymm
      (csInf_le ⟨_,periodicRayleigh_lowerBound ha.le hA hell⟩ ⟨u,hu,hm,hquot⟩)
      (periodicRayleighThreshold_floor ha.le hA hell)

/-- Strict positivity of the excess form on nonzero first-shell vectors
raises the actual first positive periodic eigenvalue above the free floor. -/
theorem periodicRayleighThreshold_strict_above_free_iff (A : Field) {a : ℝ} (ha : 0 < a)
    (hA : BoundedField A) (hell : RealElliptic A a) :
    4*Real.pi^2*a < periodicRayleighThreshold A ↔
      ∀ u : FormVector 0, u.val ≠ 0 →
        (∀ n ∉ firstPeriodicShellModes, mFourierCoeff u.val n = 0) →
        a*kinetic 0 (mFourierCoeff u.val) < (weakForm A u u).re := by
  have h := periodicRayleighThreshold_eq_free_iff_firstShell_saturation A ha hA hell
  constructor
  · intro hlt u hu hs
    exact lt_of_le_of_ne (weakForm_floor hA hell u) (fun he =>
      (ne_of_gt hlt) (h.mpr ⟨u,hu,hs,he.symm⟩))
  · intro hpos
    refine lt_of_le_of_ne (periodicRayleighThreshold_floor ha.le hA hell) ?_
    intro he
    obtain ⟨u,hu,hs,hsat⟩ := h.mp he.symm
    exact (ne_of_gt (hpos u hu hs)) hsat

end PeriodicAcoustic
