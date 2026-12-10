import PeriodicAcoustic.Class38FiniteConstantShell
import PeriodicAcoustic.Class38FiniteHopOperator

/-! The exact constant shell estimate on the physical momentum-weighted
finite bridge. -/

noncomputable section

open MeasureTheory UnitAddTorus

namespace PeriodicAcoustic.Class38

open Class37 Class43
attribute [local instance] circleHaarMeasureSpace

theorem constantFiniteHop_finiteAxialBridge_shellCompression_eq_zero
    (α : Cell → ℝ) (hα : Continuous α) (s : ℂ)
    (G : Matrix (Fin 2) (Fin 2) ℝ) (E L : ℝ) (b c : TransversePhase)
    (rows : Finset ℤ) (D : Finset (ℤ × ℤ)) (F : ℤ → Finset TransverseIndex)
    (hαF : ∀ e ∈ D, ∀ q ∉ F (e.2-e.1), mFourierCoeff (fun y => axialSliceFourierCoeff α y (e.2-e.1)) q = 0)
    (havoid : ∀ e ∈ D, ∀ q ∈ F (e.2-e.1), ∀ m,
      m ∈ freeTransverseShell G (2*Real.pi) E L (shiftedTransversePhase b c e.1) →
      m+q ∉ freeTransverseShell G (2*Real.pi) E L (shiftedTransversePhase b c e.2)) :
    let χ := constantFiniteHopShellProjection G E L b c rows
    χ.comp ((finiteAxialBridge α hα s D).comp χ) = 0 := by
  simpa only [finiteAxialBridge,finiteAxialHop,finiteHopMultiplierEdge] using
    constantFiniteHop_shellCompression_sum_eq_zero α hα G E L b c rows D F
      (fun e => axialHopMomentum s e.2 e.1) hαF havoid

end PeriodicAcoustic.Class38

