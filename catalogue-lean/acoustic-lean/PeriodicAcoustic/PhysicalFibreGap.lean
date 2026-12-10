import PeriodicAcoustic.PhysicalResolventSpectrum
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic

/-! A quantitative spectral gap gives a bounded weak solution operator.
The scale parameter converts normalized fibre energies into physical ones. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

theorem exists_fibreGapSolution (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i j, A x i j = A x j i) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) (k : Phase) {c s γ : ℝ} (hc : 0 < c) (hγ : 0 < γ)
    (hgap : ∀ energy : ℝ, Present A k (c * energy) → γ ≤ |energy - s|) :
    ∃ T : CellL2 →L[ℂ] CellL2, ‖T‖ ≤ γ⁻¹ ∧
      ∀ f : CellL2, ∃ u : FormVector k, u.val = T f ∧
        ∀ v : FormVector k, weakForm A v u =
          (c : ℂ) * ((s : ℂ) * inner ℂ v.val u.val + inner ℂ v.val f) := by
  let R := fibreResolvent A hA a ha hell k
  let d : ℝ := c * s + 1
  let den : ℝ → ℝ := fun r => 1 - d * r
  let num : ℝ → ℝ := fun r => c * r
  let g : ℝ → ℝ := fun r => num r / den r
  have hR : IsSelfAdjoint R := fibreResolvent_isSelfAdjoint A hA hsym a ha hell k
  have hlabel {r : ℝ} (hr : r ∈ spectrum ℝ R) (hr₀ : r ≠ 0) :
      γ ≤ |(r⁻¹ - 1) / c - s| := by
    apply hgap
    rw [mul_div_cancel₀ _ hc.ne']
    exact (mem_fibreResolvent_spectrum_iff_present A hA a ha hell k hr₀).mp hr
  have hfactor {r : ℝ} (hr₀ : r ≠ 0) :
      den r = r * c * ((r⁻¹ - 1) / c - s) := by
    dsimp [den, d]
    field_simp; ring
  have hden : ∀ r ∈ spectrum ℝ R, den r ≠ 0 := by
    intro r hr
    by_cases hr₀ : r = 0
    · simp [hr₀, den]
    · rw [hfactor hr₀]
      exact mul_ne_zero (mul_ne_zero hr₀ hc.ne')
        (abs_pos.mp (hγ.trans_le (hlabel hr hr₀)))
  have hdenCont : ContinuousOn den (spectrum ℝ R) := by
    dsimp [den]
    fun_prop
  have hnumCont : ContinuousOn num (spectrum ℝ R) := by
    dsimp [num]
    fun_prop
  have hgCont : ContinuousOn g (spectrum ℝ R) := hnumCont.div hdenCont hden
  let _ : IsometricContinuousFunctionalCalculus ℝ (CellL2 →L[ℂ] CellL2) IsSelfAdjoint :=
    IsSelfAdjoint.instIsometricContinuousFunctionalCalculus
  let T : CellL2 →L[ℂ] CellL2 := cfc g R
  have hT : ‖T‖ ≤ γ⁻¹ := by
    change ‖cfc g R‖ ≤ γ⁻¹
    apply norm_cfc_le (inv_nonneg.mpr hγ.le)
    intro r hr
    by_cases hr₀ : r = 0
    · simp [g, num, hr₀, hγ.le]
    have heq : g r = ((r⁻¹ - 1) / c - s)⁻¹ := by
      dsimp [g, num]
      rw [hfactor hr₀, mul_comm r c]
      simpa only [mul_one, one_div] using
        (mul_div_mul_left (1 : ℝ) ((r⁻¹ - 1) / c - s) (mul_ne_zero hc.ne' hr₀))
    rw [heq, norm_inv, Real.norm_eq_abs]
    exact inv_le_inv₀ (hγ.trans_le (hlabel hr hr₀)) hγ |>.mpr (hlabel hr hr₀)
  have hnum : cfc num R = c • R := cfc_const_mul_id c R hR
  have hdenR : cfc den R = 1 - d • R := by
    dsimp [den]
    rw [cfc_sub (fun _ : ℝ => 1) (fun r : ℝ => d * r) R continuousOn_const
        (by fun_prop),
      cfc_const (1 : ℝ) R hR, map_one, cfc_const_mul_id d R hR]
  have hcalc : (1 - d • R) * T = c • R := by
    rw [← hdenR, ← hnum]
    change cfc den R * cfc g R = _
    rw [← cfc_mul den g R hdenCont hgCont]
    refine cfc_congr fun r hr => ?_
    change den r * (num r / den r) = num r
    exact mul_div_cancel₀ _ (hden r hr)
  have hid : T = d • (R * T) + c • R := by
    rwa [sub_mul, one_mul, smul_mul_assoc, sub_eq_iff_eq_add, add_comm] at hcalc
  refine ⟨T, hT, fun f => ?_⟩
  let z : CellL2 := (d : ℂ) • T f + (c : ℂ) • f
  obtain ⟨u, hu, hw⟩ := fibreResolvent_weak_equation A hA a ha hell k z
  have hu' : u.val = T f := by
    rw [hu]
    change R z = T f
    have hp := congrArg (fun U : CellL2 →L[ℂ] CellL2 => U f) hid
    simpa [z, mul_apply_eq_comp, Complex.coe_smul] using hp.symm
  refine ⟨u, hu', fun v => ?_⟩
  have hf := hw v
  change weakForm A v u + inner ℂ v.val u.val = inner ℂ v.val z at hf
  have hz : z = (d : ℂ) • u.val + (c : ℂ) • f := by dsimp [z]; rw [hu']
  rw [hz, inner_add_right, inner_smul_right, inner_smul_right] at hf
  dsimp [d] at hf
  push_cast at hf
  linear_combination hf

end PeriodicAcoustic
