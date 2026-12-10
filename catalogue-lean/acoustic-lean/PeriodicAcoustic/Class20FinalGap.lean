import PeriodicAcoustic.Class24StretchedPhaseGap
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! The final diagonal gap rules out any nonzero vector whose relative
residual and remaining off-diagonal term are smaller than the gap. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped ENNReal

namespace PeriodicAcoustic.Class20

theorem diagonalGap_mul_norm_le
    {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : HilbertBasis ι ℂ H) (d : ι → ℂ) (u v : H) {s : ℝ} (hs : 0 ≤ s)
    (hGap : ∀ n, s ≤ ‖d n‖)
    (hCoeffs : ∀ n, B.repr v n = d n * B.repr u n) :
    s * ‖u‖ ≤ ‖v‖ := by
  have h : ‖(s : ℂ) • B.repr u‖ ≤ ‖B.repr v‖ := by
    apply lp.norm_mono (by norm_num)
    intro n
    rw [lp.coeFn_smul, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hs, hCoeffs, norm_mul]
    exact mul_le_mul_of_nonneg_right (hGap n) (norm_nonneg _)
  simpa only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs,
    LinearIsometryEquiv.norm_map] using h

theorem eq_zero_of_diagonalGap_of_relativeResidual
    {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : HilbertBasis ι ℂ H) (d : ι → ℂ) (A W : H →L[ℂ] H) (u : H)
    {s ε ρ : ℝ} (hs : 0 ≤ s) (hGap : ∀ n, s ≤ ‖d n‖)
    (hCoeffs : ∀ n, B.repr (A u - W u) n = d n * B.repr u n)
    (hW : ‖W‖ ≤ ε) (hR : ‖A u‖ ≤ ρ * ‖u‖) (hSmall : ε + ρ < s) :
    u = 0 := by
  by_contra hu
  have hLower := diagonalGap_mul_norm_le B d u (A u - W u) hs hGap hCoeffs
  have hWu : ‖W u‖ ≤ ε * ‖u‖ :=
    (W.le_opNorm u).trans (mul_le_mul_of_nonneg_right hW (norm_nonneg _))
  have hUpper : ‖A u - W u‖ ≤ (ε+ρ) * ‖u‖ := by
    linarith only [norm_sub_le (A u) (W u), hWu, hR]
  exact (hLower.trans hUpper).not_gt
    (mul_lt_mul_of_pos_right hSmall (norm_pos_iff.mpr hu))

/-- This is the terminal phase choice for a normalized model with an
explicit relative residual on the transformed physical nullvectors. -/
theorem exists_stretchedPhase_trivial_reducedKernel
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : HilbertBasis Index ℂ H) (C : ℝ) (hC : 0 ≤ C) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (h : ℝ) (_ : 0 < h) (d : Phase) (_ : ∀ i, 0 < d i) (β : Fin 2 → ℝ)
        (F : Phase → ℂ) (_ : Measurable F) (A W : Phase → H →L[ℂ] H)
        (K : Phase → Set H) (ε ρ : ℝ),
        volume {z | ‖F z‖ < Class24.stretchedPhaseGap c h d} ≤
          ENNReal.ofReal (C * (Class24.stretchedPhaseGap c h d)^2) →
        ε+ρ < Class24.stretchedPhaseGap c h d →
        (∀ r ∈ Class24.phaseBox (2*Real.pi), ∀ u ∈ K r,
          ∀ n : Index, B.repr (A r u - W r u) n =
            F (Class24.stretchedTiltedMomentum h d β (r + Class24.latticeShift (2*Real.pi) n)) *
              B.repr u n) →
        (∀ r ∈ Class24.phaseBox (2*Real.pi), ‖W r‖ ≤ ε) →
        (∀ r ∈ Class24.phaseBox (2*Real.pi), ∀ u ∈ K r, ‖A r u‖ ≤ ρ*‖u‖) →
        ∃ r ∈ Class24.phaseBox (2*Real.pi), K r ⊆ {0} := by
  obtain ⟨c,hc,hPhase⟩ := Class24.exists_stretchedTiltedPhaseGap C hC
  refine ⟨c,hc,fun h hh d hd β F hF A W K ε ρ hVol hSmall hCoeff hW hR => ?_⟩
  obtain ⟨r,hr,hGap⟩ := hPhase h hh d hd β F hF hVol
  have hs : 0 ≤ Class24.stretchedPhaseGap c h d := by
    unfold Class24.stretchedPhaseGap
    have hd₀ := hd 0
    have hd₁ := hd 1
    have hd₂ := hd 2
    positivity
  refine ⟨r,hr,fun u hu => mem_singleton_iff.mpr ?_⟩
  exact eq_zero_of_diagonalGap_of_relativeResidual B _ (A r) (W r) u hs hGap
    (hCoeff r hr u hu) (hW r hr) (hR r hr u hu) hSmall

end PeriodicAcoustic.Class20
