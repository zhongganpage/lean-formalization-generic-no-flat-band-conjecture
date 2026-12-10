import PeriodicAcoustic.Class47LinkedQuadraticPencil
import PeriodicAcoustic.Class66MatchedHeight
import PeriodicAcoustic.PotentialAffineResolventCompactness
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.Module

/-! The stationary Bloch pencil is exactly quadratic in the complex
linked phase. The chosen matching height cancels its real growing
multiplication term on the original physical graph. -/

noncomputable section

open Filter UnitAddTorus
open scoped InnerProduct InnerProductSpace Topology

namespace PeriodicAcoustic.Class66

open Class43 Class47
attribute [local instance] circleHaarMeasureSpace

def complexLinkedPhase (b c : Fin 2 → ℝ) (s : ℂ) : Fin 3 → ℂ :=
  (fun i => (linkedPhase b c 0 i : ℂ))+s • (fun i => (linkedDirection c i : ℂ))

theorem complexLinkedPhase_ofReal (b c : Fin 2 → ℝ) (s : ℝ) :
    complexLinkedPhase b c (s : ℂ) = fun i => (linkedPhase b c s i : ℂ) := by
  rw [linkedPhase_eq_add_direction]
  funext i
  simp [complexLinkedPhase,smul_eq_mul]

private theorem analytic_scalar_multiple {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {f : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ f z) (v : Y) :
    AnalyticAt ℂ (fun t => f t • v) z :=
  h.fun_smul analyticAt_const

private theorem real_smul_graphOperator (t : ℝ) (T : formGraph 0 →L[ℂ] formGraph 0) :
    t • T = (t : ℂ) • T := by
  ext u : 1
  change t • T u = (t : ℂ) • T u
  exact RCLike.real_smul_eq_coe_smul (K := ℂ) t (T u)

/-- The exact physical coefficients of the linked quadratic pencil
remain unchanged on continuation to complex axial phase. -/
theorem complexStationaryPencil_linkedQuadratic
    (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (b c : Fin 2 → ℝ) (hα : Continuous α)
    (hG : ∀ i j, Continuous (fun y => G y i j))
    (hA : BoundedField (stationaryField α G c)) (E : ℝ) (s : ℂ) :
    complexFormPencil (stationaryField α G c) hA E (complexLinkedPhase b c s) =
      formPencil (stationaryField α G c) hA E (linkedPhase b c 0) +
        s • axialProfileDerivative α hα+s^2 • axialProfileQuadratic α hα := by
  let F (z : ℂ) := complexFormPencil (stationaryField α G c) hA E (complexLinkedPhase b c z)
  let J (z : ℂ) := formPencil (stationaryField α G c) hA E (linkedPhase b c 0) +
    z • axialProfileDerivative α hα+z^2 • axialProfileQuadratic α hα
  have hF (z : ℂ) : AnalyticAt ℂ F z :=
    (analyticAt_complexFormPencil (stationaryField α G c) hA E (complexLinkedPhase b c z)).comp
      (f := complexLinkedPhase b c)
      (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
  have hJ (z : ℂ) : AnalyticAt ℂ J z :=
    (analyticAt_const.add (analytic_scalar_multiple (analyticAt_id (z := z))
      (axialProfileDerivative α hα))).add
      (analytic_scalar_multiple ((analyticAt_id (z := z)).pow 2) (axialProfileQuadratic α hα))
  have hR (t : ℝ) : F (t : ℂ) = J (t : ℂ) := by
    change complexFormPencil (stationaryField α G c) hA E (complexLinkedPhase b c (t : ℂ)) = _
    rw [complexLinkedPhase_ofReal,← formPencil_eq_complexFormPencil]
    simpa only [J,real_smul_graphOperator,Complex.ofReal_pow] using
      stationaryFormPencil_linked_quadratic α G b c hα hG hA E t
  have ht : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
    intro t h
    simpa using h
  have hEq := AnalyticOnNhd.eq_of_frequently_eq (f := F) (g := J)
    (fun z _ => hF z) (fun z _ => hJ z) (ht.frequently (Eventually.of_forall hR).frequently)
  exact congrFun hEq s

set_option maxHeartbeats 900000 in
/-- In the original physical graph the mass correction from scalar
conjugation cancels the variable-height square exactly. -/
theorem matchedStationaryPencil_operator_identity
    (b₀ : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (β c : Fin 2 → ℝ) (hb : Continuous b₀)
    (hG : ∀ i j, Continuous (fun y => G y i j))
    (hA : BoundedField (stationaryField b₀ G c)) (W : CellL2 →L[ℂ] CellL2)
    (r τ₀ γ E : ℝ) (hγ : 0 ≤ γ) (hE : 0 ≤ E) :
    let τ := matchedHeight τ₀ γ E
    let B := stationaryField b₀ G c
    let D := axialProfileDerivative b₀ hb
    let Q := axialProfileQuadratic b₀ hb
    let M := (formGraphValue 0)†.comp (formGraphValue 0)
    complexFormPencil B hA 0 (complexLinkedPhase β c ((r : ℂ)+Complex.I*(τ : ℂ)))+
        ((γ*E : ℝ) : ℂ) • Q-(E : ℂ) • M+fixedGraphPotential W =
      formPencil B hA E (linkedPhase β c r)+
        (Complex.I*(τ : ℂ)) • (D+((2*r : ℝ) : ℂ) • Q)-((τ₀^2 : ℝ) : ℂ) • Q+
          fixedGraphPotential W := by
  dsimp only
  rw [complexStationaryPencil_linkedQuadratic b₀ G β c hb hG hA 0,
    stationaryFormPencil_linked_quadratic b₀ G β c hb hG hA E r]
  have hE₀ : formPencil (stationaryField b₀ G c) hA E (linkedPhase β c 0) =
      formPencil (stationaryField b₀ G c) hA 0 (linkedPhase β c 0) -
        (E : ℂ) • (formGraphValue 0)†.comp (formGraphValue 0) := by simp [formPencil]
  rw [hE₀]
  have hτ : ((matchedHeight τ₀ γ E : ℝ) : ℂ)^2 = (τ₀ : ℂ)^2+(γ : ℂ)*(E : ℂ) := by
    exact_mod_cast matchedHeight_sq τ₀ γ E hγ hE
  simp only [real_smul_graphOperator,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_ofNat,add_pow_two,mul_pow,Complex.I_sq,hτ]
  module

end PeriodicAcoustic.Class66
