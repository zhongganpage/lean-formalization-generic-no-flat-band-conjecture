import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! Supremum-norm completeness of bounded periodic holomorphic
functions on an open axial domain in the complex plane. -/

noncomputable section

open Set Filter
open scoped Topology BoundedContinuousFunction

namespace PeriodicAcoustic.Class20

/-- The extension only serves to express differentiability on the open
ambient domain, with values outside it arbitrary. -/
def axialDomainExtension {U : Set ℂ} (f : U →ᵇ ℂ) (z : ℂ) : ℂ := by
  classical
  exact if hz : z ∈ U then f ⟨z,hz⟩ else 0

theorem axialDomainExtension_apply_mem {U : Set ℂ} (f : U →ᵇ ℂ) {z : ℂ} (hz : z ∈ U) :
    axialDomainExtension f z = f ⟨z,hz⟩ := by
  classical
  exact dite_eq_left hz

def axialHolomorphicAlgebra (U : Set ℂ) (hShift : ∀ z ∈ U, z+1 ∈ U) :
    Subalgebra ℝ (U →ᵇ ℂ) where
  carrier := {f | DifferentiableOn ℂ (axialDomainExtension f) U ∧
    ∀ z : U, f ⟨z.val+1,hShift z.val z.property⟩ = f z}
  mul_mem' := by
    rintro f g ⟨hf,hPf⟩ ⟨hg,hPg⟩
    refine ⟨(hf.mul hg).congr (fun z hz => ?_), fun z => ?_⟩
    · simp only [axialDomainExtension_apply_mem _ hz, Pi.mul_apply,
        BoundedContinuousFunction.coe_mul]
    · change f _ * g _ = f _ * g _
      rw [hPf z, hPg z]
  add_mem' := by
    rintro f g ⟨hf,hPf⟩ ⟨hg,hPg⟩
    refine ⟨(hf.add hg).congr (fun z hz => ?_), fun z => ?_⟩
    · simp only [axialDomainExtension_apply_mem _ hz, Pi.add_apply,
        BoundedContinuousFunction.coe_add]
    · change f _ + g _ = f _ + g _
      rw [hPf z, hPg z]
  algebraMap_mem' r := by
    refine ⟨(differentiableOn_const (c := r • (1 : ℂ))).congr (fun z hz => ?_), fun z => ?_⟩
    · rw [axialDomainExtension_apply_mem _ hz, BoundedContinuousFunction.algebraMap_apply]
    · simp only [BoundedContinuousFunction.algebraMap_apply]

theorem isClosed_axialHolomorphicAlgebra {U : Set ℂ} (hU : IsOpen U)
    (hShift : ∀ z ∈ U, z+1 ∈ U) :
    IsClosed (axialHolomorphicAlgebra U hShift : Set (U →ᵇ ℂ)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro F f hF hL
  have hUnif := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hL
  have hExt : TendstoUniformlyOn
      (fun n => axialDomainExtension (F n)) (axialDomainExtension f) atTop U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp hUnif ε hε] with n hn
    intro z hz
    rw [axialDomainExtension_apply_mem _ hz, axialDomainExtension_apply_mem _ hz]
    exact hn ⟨z,hz⟩
  refine ⟨hExt.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall (fun n => (hF n).1)) hU, fun z => ?_⟩
  let t : U := ⟨z.val+1,hShift z.val z.property⟩
  have hZ := (BoundedContinuousFunction.lipschitz_eval_const z).continuous.continuousAt.tendsto.comp hL
  have hT := (BoundedContinuousFunction.lipschitz_eval_const t).continuous.continuousAt.tendsto.comp hL
  have hP : (fun n => F n t) = (fun n => F n z) := funext fun n => (hF n).2 z
  change Tendsto (fun n => F n t) atTop (𝓝 (f t)) at hT
  rw [hP] at hT
  exact tendsto_nhds_unique hT hZ

theorem completeSpace_axialHolomorphicAlgebra {U : Set ℂ} (hU : IsOpen U)
    (hShift : ∀ z ∈ U, z+1 ∈ U) :
    CompleteSpace (axialHolomorphicAlgebra U hShift) :=
  (isClosed_axialHolomorphicAlgebra hU hShift).isComplete.completeSpace_coe

end PeriodicAcoustic.Class20
