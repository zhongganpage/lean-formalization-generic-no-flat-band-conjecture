import PeriodicAcoustic.Class44OutsideShellBound

/-! The first vertical commutator costs only the first derivative of a row. -/

noncomputable section

open Set UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class44

/-- Dividing a row by the positive first transverse conductivity preserves
smoothness and bounds its vertical momentum by the row's value and
momentum. The constant depends only on the fixed conductivity. -/
theorem exists_layeredRowRatio_momentum_bounds (B : UnitAddCircle → ℝ)
    (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle))) (hB : ∀ z, 0 < B z) :
    ∃ C ≥ 0, ∀ (e : Cell → ℂ) (_he : SmoothPeriodicScalar e),
      let h (x : Cell) := e x / (B (x 2) : ℂ)
      SmoothPeriodicScalar h ∧ (∀ x, (B (x 2) : ℂ)*h x = e x) ∧
        (∀ (i : Fin 3), i ≠ 2 → ∀ x t, e (x+coordinateShift i t) = e x →
          h (x+coordinateShift i t) = h x) ∧
        (∀ x, ‖h x‖ ≤ C*‖e x‖ ∧ ‖scalarMomentum 2 h x‖ ≤ C*(‖e x‖+‖scalarMomentum 2 e x‖)) := by
  let g (x : Cell) := (B (x 2) : ℂ)⁻¹
  have hg : SmoothPeriodicScalar g := by
    have hB' : ContDiff ℝ ∞ (fun y : Phase => B (y 2 : UnitAddCircle)) :=
      hBs.comp (contDiff_apply ℝ ℝ (2 : Fin 3))
    change ContDiff ℝ ∞ (fun y : Phase => (B (y 2 : UnitAddCircle) : ℂ)⁻¹)
    exact (Complex.ofRealCLM.contDiff.comp hB').inv (fun y =>
      Complex.ofReal_ne_zero.mpr (hB (y 2 : UnitAddCircle)).ne')
  let A (x : Cell) := ‖g x‖+‖scalarMomentum 2 g x‖
  have hA : Continuous A := hg.continuous.norm.add (smooth_scalarMomentum hg 2).continuous.norm
  obtain ⟨C,hC⟩ := isCompact_univ.bddAbove_image hA.continuousOn
  have hcap (x : Cell) : A x ≤ C := hC (mem_image_of_mem A (mem_univ x))
  have hC₀ : 0 ≤ C := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hcap 0)
  refine ⟨C,hC₀, fun e he => ?_⟩
  let h (x : Cell) := e x / (B (x 2) : ℂ)
  change SmoothPeriodicScalar h ∧ _
  have hmul : h = fun x => e x*g x := by funext x; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hmul]
    exact he.mul hg
  · intro x
    dsimp only [h]
    field_simp [Complex.ofReal_ne_zero.mpr (hB (x 2)).ne']
  · intro i hi x t hEq
    have hz : (x+coordinateShift i t) 2 = x 2 := by
      simp [coordinateShift, Pi.single_eq_of_ne hi.symm]
    dsimp only [h]
    rw [hEq, hz]
  · intro x
    have hg₀ : ‖g x‖ ≤ C := (le_add_of_nonneg_right (norm_nonneg _)).trans (hcap x)
    have hg₁ : ‖scalarMomentum 2 g x‖ ≤ C :=
      (le_add_of_nonneg_left (norm_nonneg _)).trans (hcap x)
    have hd : coordinateDeriv 2 h x =
        coordinateDeriv 2 e x*g x+e x*coordinateDeriv 2 g x := by
      have hh := ((he.hasDerivAt_translate x 2 0).mul (hg.hasDerivAt_translate x 2 0)).deriv
      change deriv (fun s : ℝ => e (x+coordinateShift 2 s)*g (x+coordinateShift 2 s)) 0 = _ at hh
      have hz : coordinateShift (2 : Fin 3) 0 = 0 := by
        ext i
        simp [coordinateShift]
      simpa only [coordinateDeriv, hmul, hz, add_zero] using hh
    have hM : scalarMomentum 2 h x = scalarMomentum 2 e x*g x+e x*scalarMomentum 2 g x := by
      simp only [scalarMomentum, hd]
      ring
    constructor
    · change ‖h x‖ ≤ C*‖e x‖
      rw [hmul, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right hg₀ (norm_nonneg _)
    · rw [hM, mul_add]
      calc
        _ ≤ ‖scalarMomentum 2 e x*g x‖+‖e x*scalarMomentum 2 g x‖ := norm_add_le _ _
        _ ≤ ‖scalarMomentum 2 e x‖*C+‖e x‖*C := by
          simpa only [norm_mul] using add_le_add
            (mul_le_mul_of_nonneg_left hg₀ (norm_nonneg (scalarMomentum 2 e x)))
            (mul_le_mul_of_nonneg_left hg₁ (norm_nonneg (e x)))
        _ = _ := by ring

end PeriodicAcoustic.Class44
