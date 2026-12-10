import PeriodicAcoustic.PotentialPencil
import PeriodicAcoustic.LocalZeros
import Mathlib.Topology.Algebra.Module.Cardinality

/-! The periodic weak eigen-equation with a bounded zero-order term. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- A real periodic potential with essentially bounded magnitude. -/
structure BoundedPotential (V : Cell → ℝ) : Prop where
  measurable : AEStronglyMeasurable V (volume : Measure Cell)
  bound : ∃ b : ℝ, ∀ᵐ x ∂(volume : Measure Cell), |V x| ≤ b

private theorem potential_as_field_bounded (V : Cell → ℝ) (hV : BoundedPotential V) :
    BoundedField (fun x _ _ => V x) where
  measurable _ _ := hV.measurable
  bound := by
    obtain ⟨b, hb⟩ := hV.bound
    exact ⟨b, fun _ _ => hb⟩

/-- Ordinary multiplication by the periodic potential on physical L². -/
def potentialOperator (V : Cell → ℝ) (hV : BoundedPotential V) : CellL2 →L[ℂ] CellL2 :=
  fieldEntryCLM (fun x _ _ => V x) (potential_as_field_bounded V hV) 0 0

theorem potentialOperator_ae (V : Cell → ℝ) (hV : BoundedPotential V) (u : CellL2) :
    ∀ᵐ x ∂(volume : Measure Cell), potentialOperator V hV u x = (V x : ℂ) * u x :=
  fieldEntryCLM_ae _ _ _ _ _

theorem inner_potentialOperator (V : Cell → ℝ) (hV : BoundedPotential V) (v u : CellL2) :
    inner ℂ v (potentialOperator V hV u) = ∫ x, inner ℂ (v x) ((V x : ℂ) * u x) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [potentialOperator_ae V hV u] with x hx
  rw [hx]

/-- Physical weak fibre including the bounded operator W in the zero-order term.
For multiplication, `inner_potentialOperator` gives the potential integral. -/
def PresentWithPotential (A : Field) (W : CellL2 →L[ℂ] CellL2) (k : Phase) (E : ℝ) : Prop :=
  ∃ u : FormVector k, u.val ≠ 0 ∧ ∀ v : FormVector k,
    weakForm A v u + inner ℂ v.val (W u.val) = (E : ℂ) * inner ℂ v.val u.val

theorem presentWithPotential_iff_real_pencil (A : Field) (hA : BoundedField A)
    (W : CellL2 →L[ℂ] CellL2) (E : ℝ) (k : Phase) :
    PresentWithPotential A W k E ↔
      ∃ u : formGraph 0, u ≠ 0 ∧ complexPencilWithPotential A hA E W (fun i => (k i : ℂ)) u = 0 := by
  apply kernel_under_chart (fibreChart k) _ FormVector.val
    (fun v u => weakForm A v u + inner ℂ v.val (W u.val))
    (fun v u => (E : ℂ) * inner ℂ v.val u.val)
  · intro u
    rw [chart_value]
    exact ⟨formGraph_zero_of_value_zero 0 u, fun h => h ▸ (formGraphValue 0).map_zero⟩
  · intro v u
    rw [chart_value, chart_value, chart_apply, chart_apply]
    rw [inner_complexPencilWithPotential, ← formPencil_eq_complexFormPencil A hA E k,
      inner_formPencil_physical]
    ring

/-- An omitting phase for a bounded zero-order perturbation can be found
in any open phase region once it exists somewhere. -/
theorem potential_omitted_in_open_of_witness (A : Field) (hA : BoundedField A)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a) (W : CellL2 →L[ℂ] CellL2) (E : ℝ)
    (hwitness : ∃ k, ¬ PresentWithPotential A W k E)
    (U : Set Phase) (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ k ∈ U, ¬ PresentWithPotential A W k E := by
  obtain ⟨k₀, hk₀⟩ := hwitness
  obtain ⟨q, hq⟩ := hne
  let P : Set (Fin 3 → ℂ) := {z | ∃ u : formGraph 0, u ≠ 0 ∧
    complexPencilWithPotential A hA E W z u = 0}
  let f (t : ℂ) (i : Fin 3) := (k₀ i : ℂ) + t * ((q i - k₀ i : ℝ) : ℂ)
  let g (t : ℝ) (i : Fin 3) := k₀ i + t * (q i - k₀ i)
  have hf (t : ℂ) : AnalyticAt ℂ f t :=
    AnalyticAt.pi fun _ => analyticAt_const.fun_add (analyticAt_id.fun_mul analyticAt_const)
  have hg : Continuous g := by unfold g; fun_prop
  have hfg (t : ℝ) : (fun i => (g t i : ℂ)) = f (t : ℂ) := by
    funext i
    simp [g, f]
  have hP : HasLocalHolomorphicTests P := potential_kernel_locus_hasLocalHolomorphicTests A hA a ha hell E W
  have hm : (0 : ℂ) ∉ f ⁻¹' P := by
    intro ht
    apply hk₀
    apply (presentWithPotential_iff_real_pencil A hA W E k₀).mpr
    simpa [P, f] using ht
  have hcount := (hP.preimage_line f hf).countable_real_trace_of_omitted ⟨0, hm⟩
  have hq' : (1 : ℝ) ∈ g ⁻¹' U := by
    change g 1 ∈ U
    have heq : g 1 = q := by funext i; simp [g]
    rwa [heq]
  obtain ⟨t, ht, hbad⟩ := dense_iff_inter_open.mp (hcount.dense_compl ℝ)
    (g ⁻¹' U) (ho.preimage hg) ⟨_, hq'⟩
  refine ⟨g t, ht, ?_⟩
  intro hk
  have hbad' : (t : ℂ) ∉ f ⁻¹' P := hbad
  apply hbad'
  change f (t : ℂ) ∈ P
  rw [← hfg t]
  exact (presentWithPotential_iff_real_pencil A hA W E (g t)).mp hk

end PeriodicAcoustic
