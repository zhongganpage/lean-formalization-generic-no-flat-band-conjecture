import PeriodicAcoustic.FourierChartPullback
import PeriodicAcoustic.VectorBlochFourier

/-! Dense elementary tests in the Bochner space of fixed-domain
graph sections. Each such test is a phase indicator times a spatial mode. -/

noncomputable section
open MeasureTheory UnitAddTorus Filter Set
open scoped ENNReal Topology
namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev FixedGraphSections (k : Phase) := Lp (formGraph k) 2 (volume : Measure Cell)

/-- Place a fixed Hilbert vector on a measurable phase set. -/
def phaseIndicator (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H]
    {s : Set Cell} (hs : MeasurableSet s) : H →L[ℂ] Lp H 2 (volume : Measure Cell) :=
  LinearMap.mkContinuous
    { toFun := fun v : H => indicatorConstLp 2 hs (measure_ne_top volume s) v
      map_add' := fun _ _ => indicatorConstLp_add.symm
      map_smul' := fun z v => by
        apply Lp.ext
        filter_upwards [@indicatorConstLp_coeFn _ _ _ 2 volume _ s hs (measure_ne_top _ _) (z • v),
          @indicatorConstLp_coeFn _ _ _ 2 volume _ s hs (measure_ne_top _ _) v,
          Lp.coeFn_smul z (indicatorConstLp 2 hs (measure_ne_top volume s) v)] with q ha hb hc
        change indicatorConstLp 2 hs _ (z • v) q = (z • indicatorConstLp 2 hs _ v) q
        rw [ha,hc,Pi.smul_apply,hb]
        by_cases hq : q ∈ s <;> simp [hq] }
    ((volume : Measure Cell).real s ^ (1 / (2 : ℝ≥0∞).toReal))
    (fun v => by
      change ‖indicatorConstLp 2 hs (measure_ne_top volume s) v‖ ≤ _
      rw [norm_indicatorConstLp (by norm_num) (by norm_num),mul_comm])

/-- The graph-valued elementary indicator. -/
abbrev graphIndicator (k : Phase) {s : Set Cell} (hs : MeasurableSet s) :=
  phaseIndicator (formGraph k) hs

/-- Indicators of measurable phase sets multiplied by a single spatial
Fourier mode, together with its graph derivatives. -/
def elementaryGraphSections (k : Phase) : Set (FixedGraphSections k) :=
  {F | ∃ (s : Set Cell) (hs : MeasurableSet s) (n : Index), F = graphIndicator k hs (phaseGraphMode k n)}

/-- The elementary graph sections have dense complex linear span. This
holds at every choice of reference phase for the graph coordinate. -/
theorem elementaryGraphSections_dense (k : Phase) :
    (Submodule.span ℂ (elementaryGraphSections k)).topologicalClosure = ⊤ := by
  let K := (Submodule.span ℂ (elementaryGraphSections k)).topologicalClosure
  have hK : IsClosed (K : Set (FixedGraphSections k)) := Submodule.isClosed_topologicalClosure _
  apply top_unique
  intro F _
  apply Lp.induction (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (fun x => x ∈ K) _ _ hK F
  · intro v s hs hμ
    change graphIndicator k hs v ∈ K
    have hsum := (graphIndicator k hs).hasSum (hasSum_phaseGraphMode k v)
    apply hK.mem_of_tendsto hsum
    apply Eventually.of_forall
    intro S
    apply K.sum_mem
    intro n _
    rw [map_smul]
    apply K.smul_mem
    apply Submodule.le_topologicalClosure
    exact Submodule.subset_span ⟨s,hs,n,rfl⟩
  · intro _ _ _ _ _ hf hg
    exact K.add_mem hf hg

/-- To verify a closed complex-linear constraint on all graph sections it
is enough to check each indicator-mode test. -/
theorem eq_top_of_graphIndicators (k : Phase) (K : Submodule ℂ (FixedGraphSections k))
    (hK : IsClosed (K : Set (FixedGraphSections k)))
    (h : ∀ (s : Set Cell) (hs : MeasurableSet s) (n : Index),
      graphIndicator k hs (phaseGraphMode k n) ∈ K) : K = ⊤ := by
  have hsub : Submodule.span ℂ (elementaryGraphSections k) ≤ K := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s,hs,n,rfl⟩
    exact h s hs n
  apply top_unique
  rw [← elementaryGraphSections_dense k]
  exact Submodule.topologicalClosure_minimal _ hsub hK

end PeriodicAcoustic
