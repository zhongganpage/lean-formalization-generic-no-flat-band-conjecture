import PeriodicAcoustic.R149DerivativeEscape
import PeriodicAcoustic.R149PhysicalDerivative
import PeriodicAcoustic.EtaBalancedRayModes
import PeriodicAcoustic.FourierChartPullback
import Mathlib.Analysis.Calculus.Deriv.Star

/-! One nonzero outgoing entry of a genuine two-state crossing omits the energy. -/

noncomputable section

open Filter UnitAddTorus
open scoped Matrix Topology InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Remark149

open Class43 Inertia.R159

/-- With both states of the crossing included in the basis, symmetry
fixes the opposite off-diagonal derivative. The remaining diagonal entry
is arbitrary. -/
theorem eventually_omits_of_two_state_tangent (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i j, A x i j = A x j i) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) (E : ℝ) (k d : Phase)
    (b : Module.Basis (Fin 2) ℂ (formPencil A hA E k).ker) (z : ℂ)
    (hdiag : HasDerivAt (fun s : ℝ =>
      weakForm A (fibreChart (k+s • d) (b 0)) (fibreChart (k+s • d) (b 0))) 0 0)
    (hout : HasDerivAt (fun s : ℝ =>
      weakForm A (fibreChart (k+s • d) (b 1)) (fibreChart (k+s • d) (b 0))) z 0)
    (hz : z ≠ 0) :
    ∀ᶠ s : ℝ in 𝓝[≠] 0, ¬ Present A (k+s • d) E := by
  let B := inner ℂ (b 1) (formPencilCrossingDerivative A hA E k d (b 1))
  let D : Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), conj z; z, B]
  have hrev : HasDerivAt (fun s : ℝ =>
      weakForm A (fibreChart (k+s • d) (b 0)) (fibreChart (k+s • d) (b 1))) (conj z) 0 := by
    simpa only [Complex.star_def, Inertia.weakForm_conjugate hsym] using hout.star
  have hD (i j : Fin 2) : HasDerivAt (fun s : ℝ =>
      weakForm A (fibreChart (k+s • d) (b i)) (fibreChart (k+s • d) (b j))) (D i j) 0 := by
    fin_cases i <;> fin_cases j
    · exact hdiag
    · exact hrev
    · exact hout
    · exact hasDerivAt_weakForm_crossing_pairing A hA E k d (b 1) (b 1)
  have hDet : D.det ≠ 0 := by
    intro h
    have hp : D.det.re < 0 := offDiagonal_det_real_neg B z hz
    simp [h] at hp
  exact eventually_omits_of_full_derivative_matrix A hA hsym a ha hell E k d b D hD hDet

/-- The constant plane-wave family is the same chart vector at all phases.
Thus the two physical pairings with that family supply the two-state test. -/
theorem etaBalanced_eventually_omits_of_two_state_tangent (η b : ℝ) (hη : |η| < 1)
    (negative : Bool) (d : Phase)
    (B : Module.Basis (Fin 2) ℂ
      (formPencil (etaField η) (etaField_bounded η) (etaBalancedEnergy b 0)
        (etaBalancedPhase negative b)).ker)
    (hB : ((B 0 : formGraph 0)) = phaseGraphMode 0 (0 : Index)) (z : ℂ)
    (hdiag : HasDerivAt (fun s : ℝ =>
      weakForm (etaField η) (modeVector (etaBalancedPhase negative b+s • d) 0)
        (modeVector (etaBalancedPhase negative b+s • d) 0)) 0 0)
    (hout : HasDerivAt (fun s : ℝ =>
      weakForm (etaField η) (fibreChart (etaBalancedPhase negative b+s • d) (B 1))
        (modeVector (etaBalancedPhase negative b+s • d) 0)) z 0)
    (hz : z ≠ 0) :
    ∀ᶠ s : ℝ in 𝓝[≠] 0,
      ¬ Present (etaField η) (etaBalancedPhase negative b+s • d) (etaBalancedEnergy b 0) := by
  have hchart (k : Phase) : fibreChart k (B 0) = modeVector k 0 := by
    rw [hB]
    apply FormVector.val_injective k
    rw [chart_value, phaseGraphMode_value]
    rfl
  have ha : 0 < min (1/50 : ℝ) (1-|η|) := lt_min (by norm_num) (sub_pos.mpr hη)
  exact eventually_omits_of_two_state_tangent _ _ (etaField_symmetric η) _ ha
    (etaField_elliptic η) _ _ d B z
    (by simpa only [hchart] using hdiag) (by simpa only [hchart] using hout) hz

end PeriodicAcoustic.Remark149
