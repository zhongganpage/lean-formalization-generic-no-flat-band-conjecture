import PeriodicAcoustic.Class37CentralReferenceGap
import PeriodicAcoustic.Class37ConstantCentralGap
import PeriodicAcoustic.Class37VariableTransversePanel
import PeriodicAcoustic.Class37StrongTransverse

/-! Verified phase-selection inputs for the strong-transverse theorem. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class37

open Class35 Class43
attribute [local instance] circleHaarMeasureSpace

theorem shiftedTransversePhase_eq_add_smul (b c : TransversePhase) (r : ℤ) :
    shiftedTransversePhase b c r = b+(2*Real.pi*(r : ℝ)) • c := by
  funext i
  simp only [shiftedTransversePhase,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem exists_uniform_centralReferenceWeakGap_of_thinBand
    (N : ℕ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(z i*z j))
    (hsmall : UniformTransverseThinBand G) :
    ∃ g > 0, ∀ (c : TransversePhase) (E : ℝ),
      ∃ b ∈ transversePhaseBox (2*Real.pi), CentralReferenceWeakGap G hG N b c E g := by
  obtain ⟨g,hg,hpanel⟩ := exists_uniform_transverseWeak_axial_panel N G hG hGsym hGpos hsmall
  refine ⟨g,hg,fun c E => ?_⟩
  obtain ⟨b,hb,havoid⟩ := hpanel c E
  refine ⟨b,hb,centralReferenceWeakGap_of_transverse_omission G hG hGsym hGpos N b c E hg
    (transverseReferenceBounded G hG c) (fun r hr F hF => ?_)⟩
  rw [shiftedTransversePhase_eq_add_smul]
  exact havoid r (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2 F hF

theorem constantTransverse_pointwisePositive
    (M : Matrix (Fin 2) (Fin 2) ℝ) {a : ℝ} (ha : 0 < a)
    (hell : ∀ x : TransversePhase, a*(x 0^2+x 1^2) ≤ transverseQuadratic M x) :
    ∀ (_ : TransverseCell) (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, M i j*(z i*z j) := by
  intro _ z hz
  have hnorm : 0 < z 0^2+z 1^2 := by
    by_contra! h
    have h₀ : z 0 = 0 := by nlinarith [sq_nonneg (z 1)]
    have h₁ : z 1 = 0 := by nlinarith [sq_nonneg (z 0)]
    apply hz
    funext i
    fin_cases i <;> assumption
  exact (mul_pos ha hnorm).trans_le (hell z)

theorem exists_constantTransverse_centralReferenceWeakGap
    (N : ℕ) (M : Matrix (Fin 2) (Fin 2) ℝ) (hMsym : ∀ i j, M i j = M j i)
    {a : ℝ} (ha : 0 < a)
    (hell : ∀ x : TransversePhase, a*(x 0^2+x 1^2) ≤ transverseQuadratic M x)
    (c : TransversePhase) (E : ℝ) :
    ∃ b ∈ transversePhaseBox (2*Real.pi),
      CentralReferenceWeakGap (fun _ => M) (fun _ _ => continuous_const)
        N b c E (constantTransverseCentralRadius N M) := by
  obtain ⟨b,hb,hpanel⟩ := exists_constant_transverse_central_closed_bands N M hMsym ha hell c E
  have hdet := (transverseQuadratic_floor_diagonal_det_pos M hMsym ha hell).2
  have hg := constantTransverseCentralRadius_pos N M hdet
  exact ⟨b,hb,centralReferenceWeakGap_of_transverse_omission (fun _ => M)
    (fun _ _ => continuous_const) (fun _ => hMsym) (constantTransverse_pointwisePositive M ha hell)
    N b c E hg (transverseReferenceBounded (fun _ => M) (fun _ _ => continuous_const) c) hpanel⟩

end PeriodicAcoustic.Class37
