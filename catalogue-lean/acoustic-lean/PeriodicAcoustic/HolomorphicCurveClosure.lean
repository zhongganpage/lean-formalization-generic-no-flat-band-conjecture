import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-! The norm closure of holomorphic curves on a compact parameter set
consists of curves holomorphic on its interior. -/

noncomputable section

open Set Filter
open scoped Topology BoundedContinuousFunction

namespace PeriodicAcoustic

/-- A bounded continuous curve on a parameter set, extended by zero
only to give a function on which the usual complex derivative is defined. -/
def extendBoundedCurve {E : Type*} [PseudoMetricSpace E] [Zero E] {K : Set ℂ}
    (f : K →ᵇ E) (z : ℂ) : E := by
  classical
  exact if hz : z ∈ K then f ⟨z,hz⟩ else 0

@[simp]
theorem extendBoundedCurve_apply {E : Type*} [PseudoMetricSpace E] [Zero E] {K : Set ℂ}
    (f : K →ᵇ E) (z : K) : extendBoundedCurve f (z : ℂ) = f z := by
  simp [extendBoundedCurve, z.property]

/-- Evaluation of a norm-continuous family is jointly continuous at all
interior parameters, even if the outer extension is discontinuous at the boundary. -/
theorem continuousAt_uncurry_extendBoundedCurve {E : Type*} [PseudoMetricSpace E] [Zero E]
    {K : Set ℂ} (f : K →ᵇ E) {z : ℂ} (hz : z ∈ interior K) :
    ContinuousAt (Function.uncurry (extendBoundedCurve (K := K) (E := E))) (f,z) := by
  let P : Set ((K →ᵇ E) × ℂ) := Prod.snd ⁻¹' interior K
  have hP : IsOpen P := isOpen_interior.preimage continuous_snd
  have hp : (f,z) ∈ P := hz
  suffices h : ContinuousOn (Function.uncurry (extendBoundedCurve (K := K) (E := E))) P from
    h.continuousAt (hP.mem_nhds hp)
  rw [continuousOn_iff_continuous_domRestrict]
  let j (q : P) : K := ⟨q.1.2, interior_subset q.2⟩
  have hj : Continuous j := (continuous_snd.comp continuous_subtype_val).subtype_mk _
  have he : Continuous (fun q : P => q.1.1 (j q)) :=
    (continuous_fst.comp continuous_subtype_val).eval hj
  convert he using 1
  ext q
  exact extendBoundedCurve_apply q.1.1 (j q)

/-- Norm convergence of bounded curves gives uniform convergence on the
entire original parameter set. -/
theorem tendstoUniformlyOn_extendBoundedCurve {E ι : Type*} [PseudoMetricSpace E] [Zero E]
    {K : Set ℂ} {l : Filter ι} {F : ι → K →ᵇ E} {f : K →ᵇ E}
    (hF : Tendsto F l (𝓝 f)) :
    TendstoUniformlyOn (fun i => extendBoundedCurve (F i)) (extendBoundedCurve f) l K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hF.eventually (Metric.ball_mem_nhds f hε)] with i hi z hz
  let u : K := ⟨z,hz⟩
  change dist (extendBoundedCurve f (u : ℂ)) (extendBoundedCurve (F i) (u : ℂ)) < ε
  rw [extendBoundedCurve_apply, extendBoundedCurve_apply]
  exact (BoundedContinuousFunction.dist_coe_le_dist u).trans_lt (by
    simpa only [Metric.mem_ball, dist_comm] using hi)

/-- A bounded curve in the uniform closure of a family holomorphic on
the interior is itself holomorphic there. This works with the full closure,
without extracting a particular sequence. -/
theorem differentiableOn_extendBoundedCurve_of_mem_closure {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {K : Set ℂ} {A : Set (K →ᵇ E)} {f : K →ᵇ E} (hf : f ∈ closure A)
    (hA : ∀ g ∈ A, DifferentiableOn ℂ (extendBoundedCurve g) (interior K)) :
    DifferentiableOn ℂ (extendBoundedCurve f) (interior K) := by
  have : NeBot (𝓝[A] f) := mem_closure_iff_nhdsWithin_neBot.mp hf
  have hconv := tendstoUniformlyOn_extendBoundedCurve
    (show Tendsto id (𝓝[A] f) (𝓝 f) from tendsto_id.mono_left nhdsWithin_le_nhds)
  exact (hconv.mono interior_subset).tendstoLocallyUniformlyOn.differentiableOn
    (eventually_of_mem self_mem_nhdsWithin hA) isOpen_interior

/-- A closed pointwise property of bounded curves also holds throughout
their uniform closure. -/
theorem apply_mem_of_boundedCurve_mem_closure {E : Type*} [PseudoMetricSpace E]
    {K : Set ℂ} {A : Set (K →ᵇ E)} {f : K →ᵇ E} (hf : f ∈ closure A)
    (z : K) {B : Set E} (hB : IsClosed B) (hA : ∀ g ∈ A, g z ∈ B) : f z ∈ B :=
  closure_minimal hA (hB.preimage (continuous_id.eval_const z)) hf

end PeriodicAcoustic
