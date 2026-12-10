import PeriodicAcoustic.Class20ComplexUniformLimit
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! Bounded jointly holomorphic periodic functions form a complete
algebra in the supremum norm. -/

noncomputable section

open Set Filter
open scoped Topology BoundedContinuousFunction

namespace PeriodicAcoustic.Class20

variable {H : Type*} [NormedAddCommGroup H]

/-- Extend a bounded function by zero to state its differentiability
on the ambient open parameter domain. -/
def parameterDomainExtension {U : Set H} (f : U →ᵇ ℂ) (x : H) : ℂ := by
  classical
  exact if hx : x ∈ U then f ⟨x,hx⟩ else 0

theorem parameterDomainExtension_apply_mem {U : Set H} (f : U →ᵇ ℂ) {x : H} (hx : x ∈ U) :
    parameterDomainExtension f x = f ⟨x,hx⟩ := by
  classical
  exact dite_eq_left hx

variable [NormedSpace ℂ H]

/-- The period vector specifies axial translation while retaining all
other complex parameters. -/
def parameterHolomorphicAlgebra (U : Set H) (d : H) (hShift : ∀ x ∈ U, x+d ∈ U) :
    Subalgebra ℝ (U →ᵇ ℂ) where
  carrier := {f | DifferentiableOn ℂ (parameterDomainExtension f) U ∧
    ∀ x : U, f ⟨x.val+d,hShift x.val x.property⟩ = f x}
  mul_mem' := by
    rintro f g ⟨hf,hPf⟩ ⟨hg,hPg⟩
    refine ⟨(hf.mul hg).congr (fun x hx => ?_), fun x => ?_⟩
    · simp only [parameterDomainExtension_apply_mem _ hx, Pi.mul_apply,
        BoundedContinuousFunction.coe_mul]
    · change f _ * g _ = f _ * g _
      rw [hPf x,hPg x]
  add_mem' := by
    rintro f g ⟨hf,hPf⟩ ⟨hg,hPg⟩
    refine ⟨(hf.add hg).congr (fun x hx => ?_), fun x => ?_⟩
    · simp only [parameterDomainExtension_apply_mem _ hx, Pi.add_apply,
        BoundedContinuousFunction.coe_add]
    · change f _ + g _ = f _ + g _
      rw [hPf x,hPg x]
  algebraMap_mem' a := by
    refine ⟨(differentiableOn_const (c := a • (1 : ℂ))).congr (fun x hx => ?_), fun x => ?_⟩
    · rw [parameterDomainExtension_apply_mem _ hx, BoundedContinuousFunction.algebraMap_apply]
    · simp only [BoundedContinuousFunction.algebraMap_apply]

theorem isClosed_parameterHolomorphicAlgebra {U : Set H} (hU : IsOpen U)
    (d : H) (hShift : ∀ x ∈ U, x+d ∈ U) :
    IsClosed (parameterHolomorphicAlgebra U d hShift : Set (U →ᵇ ℂ)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro F f hF hL
  have hUnif := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hL
  have hExt : TendstoUniformlyOn
      (fun n => parameterDomainExtension (F n)) (parameterDomainExtension f) atTop U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp hUnif ε hε] with n hn
    intro x hx
    rw [parameterDomainExtension_apply_mem _ hx, parameterDomainExtension_apply_mem _ hx]
    exact hn ⟨x,hx⟩
  refine ⟨differentiableOn_of_tendstoUniformlyOn_complex hU (fun n => (hF n).1) hExt,fun x => ?_⟩
  let t : U := ⟨x.val+d,hShift x.val x.property⟩
  have hx := (BoundedContinuousFunction.lipschitz_eval_const x).continuous.continuousAt.tendsto.comp hL
  have ht := (BoundedContinuousFunction.lipschitz_eval_const t).continuous.continuousAt.tendsto.comp hL
  have hP : (fun n => F n t) = (fun n => F n x) := funext fun n => (hF n).2 x
  change Tendsto (fun n => F n t) atTop (𝓝 (f t)) at ht
  rw [hP] at ht
  exact tendsto_nhds_unique ht hx

theorem completeSpace_parameterHolomorphicAlgebra {U : Set H} (hU : IsOpen U)
    (d : H) (hShift : ∀ x ∈ U, x+d ∈ U) :
    CompleteSpace (parameterHolomorphicAlgebra U d hShift) :=
  (isClosed_parameterHolomorphicAlgebra hU d hShift).isComplete.completeSpace_coe

end PeriodicAcoustic.Class20