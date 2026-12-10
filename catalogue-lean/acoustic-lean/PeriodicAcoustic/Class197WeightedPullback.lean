import PeriodicAcoustic.Class197FlowModes
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-! Realization of the gauged Bloch group as a weighted L² pullback. -/

noncomputable section

open MeasureTheory

namespace PeriodicAcoustic.Class197

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  (μ : Measure X)

omit [TopologicalSpace X] in
private theorem compLp_congr {f g : X → X} (h : f = g)
    (hf : MeasurePreserving f μ μ) (hg : MeasurePreserving g μ μ) (u : Lp ℂ 2 μ) :
    Lp.compMeasurePreserving f hf u = Lp.compMeasurePreserving g hg u := by
  subst g
  rfl

def phasedLpPullback (Φ : ℝ → C(X,X)) (hμ : ∀ a, MeasurePreserving (Φ a) μ μ)
    (T θ a : ℝ) : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ where
  toLinearMap := flowPhase ((a/T)*θ) • Lp.compMeasurePreservingₗ ℂ (Φ a) (hμ a)
  norm_map' u := by
    change ‖flowPhase ((a/T)*θ) • Lp.compMeasurePreserving (Φ a) (hμ a) u‖ = ‖u‖
    rw [norm_smul,norm_flowPhase,one_mul,Lp.norm_compMeasurePreserving]

@[simp] theorem phasedLpPullback_apply (Φ : ℝ → C(X,X)) (hμ : ∀ a, MeasurePreserving (Φ a) μ μ)
    (T θ a : ℝ) (u : Lp ℂ 2 μ) :
    phasedLpPullback μ Φ hμ T θ a u = flowPhase ((a/T)*θ) • Lp.compMeasurePreserving (Φ a) (hμ a) u := rfl

theorem phasedLpPullback_add (Φ : ℝ → C(X,X)) (hμ : ∀ a, MeasurePreserving (Φ a) μ μ)
    (hAdd : ∀ a b x, Φ (a+b) x = Φ b (Φ a x)) (T θ a b : ℝ) (u : Lp ℂ 2 μ) :
    phasedLpPullback μ Φ hμ T θ (a+b) u =
      phasedLpPullback μ Φ hμ T θ a (phasedLpPullback μ Φ hμ T θ b u) := by
  simp only [phasedLpPullback_apply,add_div,add_mul,flowPhase_add]
  have hComp := compLp_congr μ (g := (Φ b : X → X) ∘ (Φ a : X → X))
    (funext (hAdd a b)) (hμ (a+b)) ((hμ b).comp (hμ a)) u
  rw [Lp.compMeasurePreserving_comp_apply u (hμ b) (hμ a)] at hComp
  rw [hComp]
  change _ = flowPhase ((a/T)*θ) • Lp.compMeasurePreservingₗ ℂ (Φ a) (hμ a)
    (flowPhase ((b/T)*θ) • Lp.compMeasurePreserving (Φ b) (hμ b) u)
  rw [map_smul,smul_smul]
  rfl

theorem phasedLpPullback_zero (Φ : ℝ → C(X,X)) (hμ : ∀ a, MeasurePreserving (Φ a) μ μ)
    (hZero : ∀ x, Φ 0 x = x) (T θ : ℝ) (u : Lp ℂ 2 μ) :
    phasedLpPullback μ Φ hμ T θ 0 u = u := by
  simp only [phasedLpPullback_apply,zero_div,zero_mul,flowPhase_zero,one_smul]
  rw [compLp_congr μ (g := id) (funext hZero) (hμ 0) (MeasurePreserving.id μ),Lp.compMeasurePreserving_id_apply]

theorem phasedLpPullback_return (Φ : ℝ → C(X,X)) (hμ : ∀ a, MeasurePreserving (Φ a) μ μ)
    {T θ : ℝ} (hT : T ≠ 0) (hReturn : ∀ x, Φ T x = x) (u : Lp ℂ 2 μ) :
    phasedLpPullback μ Φ hμ T θ T u = flowPhase θ • u := by
  rw [phasedLpPullback_apply,div_self hT,one_mul,
    compLp_congr μ (g := id) (funext hReturn) (hμ T) (MeasurePreserving.id μ),Lp.compMeasurePreserving_id_apply]

variable [BorelSpace X] [R1Space X] [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ]

/-- The weighted periodic pullbacks give a strongly continuous unitary
group once the lifted deck phase is put in the scalar time gauge. -/
def weightedLpBlochReturnFlow (Φ : ℝ → C(X,X)) (hΦ : Continuous Φ)
    (hμ : ∀ a, MeasurePreserving (Φ a) μ μ) {T θ : ℝ} (hT : T ≠ 0)
    (hAdd : ∀ a b x, Φ (a+b) x = Φ b (Φ a x)) (hZero : ∀ x, Φ 0 x = x)
    (hReturn : ∀ x, Φ T x = x) : BlochReturnFlow (Lp ℂ 2 μ) T θ := by
  let P := phasedLpPullback μ Φ hμ T θ
  have hSurj (a : ℝ) : Function.Surjective (P a) := by
    intro u
    refine ⟨P (-a) u,?_⟩
    have hh := phasedLpPullback_add μ Φ hμ hAdd T θ a (-a) u
    rw [add_neg_cancel,phasedLpPullback_zero μ Φ hμ hZero] at hh
    exact hh.symm
  let V (a : ℝ) := LinearIsometryEquiv.ofSurjective (P a) (hSurj a)
  have hV (a : ℝ) (u : Lp ℂ 2 μ) : V a u = P a u := rfl
  refine ⟨V,?_,?_,?_,?_⟩
  · intro u
    rw [hV]
    exact phasedLpPullback_zero μ Φ hμ hZero T θ u
  · intro a b u
    simp only [hV]
    exact phasedLpPullback_add μ Φ hμ hAdd T θ a b u
  · intro u
    have hPull : Continuous (fun a => Lp.compMeasurePreserving (Φ a) (hμ a) u) :=
      (continuous_const : Continuous (fun _ : ℝ => u)).compMeasurePreservingLp hΦ hμ (by norm_num)
    have hPhase : Continuous (fun a : ℝ => flowPhase ((a/T)*θ)) := by unfold flowPhase; fun_prop
    have hProd := (continuous_smul : Continuous (fun p : ℂ × Lp ℂ 2 μ => p.1 • p.2)).comp
      (hPhase.prodMk hPull)
    simpa only [Function.comp_def,hV,P,phasedLpPullback_apply] using hProd
  · intro u
    rw [hV]
    exact phasedLpPullback_return μ Φ hμ hT hReturn u

end PeriodicAcoustic.Class197
