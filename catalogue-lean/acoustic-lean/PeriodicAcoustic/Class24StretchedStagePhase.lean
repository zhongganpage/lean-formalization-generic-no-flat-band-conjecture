import PeriodicAcoustic.Class20FinalGap
import PeriodicAcoustic.Class20TransformedStageResidual

/-! The determinant-scaled terminal phase choice applies to the actual
sequence of invertible normal-form vector transformations. -/

noncomputable section

open Set MeasureTheory UnitAddTorus
open scoped BigOperators ENNReal

namespace PeriodicAcoustic.Class24

open Class20

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]

theorem exists_stretchedPhase_eliminates_initialKernel_of_stageApproximation
    (B : HilbertBasis Index ℂ H) (C : ℝ) (hC : 0 ≤ C) :
    ∃ c > 0,
      ∀ (h : ℝ) (_ : 0 < h) (_ : h ≤ 1) (d : Phase) (_ : ∀ i, 0 < d i) (β : Fin 2 → ℝ)
        (F : Phase → ℂ) (_ : Measurable F) (N : ℕ)
        (A S T : Phase → ℕ → H →L[ℂ] H) (W : Phase → H →L[ℂ] H)
        (K : Phase → Set H) (a : ℕ → ℝ) (Cerr aMin ε : ℝ) (_ : 0 ≤ Cerr),
        (∀ r ∈ phaseBox (2*Real.pi), ∀ j < N, ‖T r j‖ ≤ 1/2) →
        (∀ r ∈ phaseBox (2*Real.pi), ∀ j < N,
          ‖A r (j+1)-exactNormalFormStage (A r j) (S r j) (T r j) h‖ ≤ Cerr*Real.exp (-a j/h)) →
        (∀ r ∈ phaseBox (2*Real.pi), ∀ j < N,
          ∑ k ∈ Finset.Ico (j+1) N, 2*(‖S r k‖+‖T r k‖) ≤ a j/2) →
        (∀ j < N, aMin ≤ a j) →
        (∀ r ∈ phaseBox (2*Real.pi), ∀ v ∈ K r, A r 0 v = 0) →
        (∀ r ∈ phaseBox (2*Real.pi), ‖W r‖ ≤ ε) →
        (∀ r ∈ phaseBox (2*Real.pi), ∀ v ∈ K r, ∀ n : Index,
          let u := normalFormStageVector (S r) (T r) h v N
          B.repr (A r N u-W r u) n =
            F (stretchedTiltedMomentum h d β (r+latticeShift (2*Real.pi) n))*B.repr u n) →
        volume {z | ‖F z‖ < stretchedPhaseGap c h d} ≤
          ENNReal.ofReal (C*(stretchedPhaseGap c h d)^2) →
        ε+(N : ℝ)*Cerr*Real.exp (-aMin/(2*h)) < stretchedPhaseGap c h d →
        ∃ r ∈ phaseBox (2*Real.pi), K r ⊆ {0} := by
  obtain ⟨c,hc,hPhase⟩ := exists_stretchedPhase_trivial_reducedKernel B C hC
  refine ⟨c,hc,fun h hh hh₁ d hd β F hF N A S T W K a Cerr aMin ε hCerr hT hApprox hTail hMin
    hInit hW hCoeff hVol hSmall => ?_⟩
  let V (r : Phase) (v : H) := normalFormStageVector (S r) (T r) h v N
  let K' (r : Phase) := V r '' K r
  let ρ := (N : ℝ)*Cerr*Real.exp (-aMin/(2*h))
  have hZero (r : Phase) (m : ℕ) : normalFormStageVector (S r) (T r) h (0 : H) m = 0 := by
    induction m with
    | zero => rfl
    | succ m ih => simp only [normalFormStageVector,ih,map_zero]
  have hFinal (r : Phase) (hr : r ∈ phaseBox (2*Real.pi)) (v : H) (hv : v ∈ K r) (hv₀ : v ≠ 0) :
      V r v ≠ 0 ∧ ‖A r N (V r v)‖/‖V r v‖ ≤ ρ := by
    have h := transformedVector_residual_le_of_stageApproximation
      (A r) (S r) (T r) v hv₀ N h Cerr aMin hh hh₁ hCerr a (hT r hr) (hApprox r hr) (hTail r hr) hMin
    simpa only [V,ρ,hInit r hr v hv,norm_zero,zero_div,mul_zero,zero_add] using h
  have hRel (r : Phase) (hr : r ∈ phaseBox (2*Real.pi)) (u : H) (hu : u ∈ K' r) :
      ‖A r N u‖ ≤ ρ*‖u‖ := by
    obtain ⟨v,hv,rfl⟩ := hu
    by_cases hv₀ : v = 0
    · subst v
      simp only [V,hZero,map_zero,norm_zero,mul_zero,le_refl]
    · obtain ⟨hNZ,hBound⟩ := hFinal r hr v hv hv₀
      exact (div_le_iff₀ (norm_pos_iff.mpr hNZ)).mp hBound
  obtain ⟨r,hr,hK'⟩ := hPhase h hh d hd β F hF (fun r => A r N) W K' ε ρ hVol hSmall
    (fun r hr u hu n => by
      obtain ⟨v,hv,rfl⟩ := hu
      exact hCoeff r hr v hv n)
    hW hRel
  refine ⟨r,hr,fun v hv => ?_⟩
  by_contra hv'
  have hv₀ : v ≠ 0 := fun h => hv' (Set.mem_singleton_iff.mpr h)
  exact (hFinal r hr v hv hv₀).1 (Set.mem_singleton_iff.mp (hK' ⟨v,hv,rfl⟩))

end PeriodicAcoustic.Class24
