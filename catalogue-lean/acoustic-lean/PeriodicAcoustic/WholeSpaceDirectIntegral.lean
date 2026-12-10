import PeriodicAcoustic.WholeSpaceOperator
import PeriodicAcoustic.FibreResolventField
import PeriodicAcoustic.WholeSpaceFloquet

/-! The resolvent and operator-graph forms of Floquet decomposition on the
physical Euclidean and periodic Hilbert spaces. -/

noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

set_option maxHeartbeats 1400000 in
/-- At the negative reference energy, Bloch conjugacy sends the physical
Euclidean resolvent to pointwise application of the physical fibre resolvent. -/
theorem wholeSpaceResolvent_bloch (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) (f : WholeSpaceL2) :
    periodicWholeSpaceBlochEquiv (wholeSpaceResolvent A hA a ha hell f) =
      referenceResolventSection A hA a ha hell (periodicWholeSpaceBlochEquiv f) := by
  let B := periodicWholeSpaceBlochEquiv
  let U := referenceGraphSection A hA a ha hell (B f)
  let F := blochFormDataEquiv.symm (phaseGraphSectionMap U)
  have hB : blochFormData F = phaseGraphSectionMap U := blochFormDataEquiv.apply_symm_apply _
  have hF : F ∈ wholeSpaceClosedForm := (wholeSpaceClosedForm_iff_blochGraph F).mpr (by
    rw [hB]
    exact (phaseGraphSectionMap_range _).mp ⟨U, rfl⟩)
  let u := wholeSpaceGraphOfData F hF
  have hu : wholeSpaceGraphData u = F := rfl
  have huv : wholeSpaceGraphValue u = F none := rfl
  have hweak (v : wholeSpaceGraph) :
      wholeSpaceWeakPairing A hA (-1) (wholeSpaceGraphData v) (wholeSpaceGraphData u) =
        inner ℂ (wholeSpaceGraphValue v) f := by
    let G := wholeSpaceGraphData v
    have hG : G ∈ wholeSpaceClosedForm := wholeSpaceGraphData_mem v
    obtain ⟨V, hV⟩ := (phaseGraphSectionMap_range _).mpr ((wholeSpaceClosedForm_iff_blochGraph G).mp hG)
    have he : B (wholeSpaceGraphValue v) = phaseGraphSectionMap V none := (congrFun hV none).symm
    rw [hu, wholeSpaceWeakPairing_eq_integral, hB, ← B.inner_map_map, L2.inner_def, he]
    change (∫ q : Cell, coordinateWeakPairing A hA (-1) (fun j => blochFormData G j q)
      (fun j => phaseGraphSectionMap U j q)) = _
    rw [← hV]
    apply integral_congr_ae
    filter_upwards [pairing_section_eq_pencil A hA (-1) U V, phaseGraphSectionMap_ae V,
      referenceGraphSection_solves_ae A hA a ha hell (B f)] with q hq hv hr
    rw [hq, hr.1, ContinuousLinearMap.adjoint_inner_right, hv none]
    change inner ℂ (formGraphValue 0 (V q)) (B f q) =
      inner ℂ (formGraphValue _ (formGraphShift 0 (blochPhaseLift q) (V q))) (B f q)
    rw [formGraphValue_shift]
  rw [← wholeSpaceResolvent_unique A hA a ha hell f u hweak, huv]
  change blochFormData F none = _
  rw [hB]
  apply Lp.ext
  filter_upwards [phaseGraphSectionMap_ae U, referenceGraphSection_solves_ae A hA a ha hell (B f)] with q hq hr
  rw [hq none]
  change formGraphValue _ (formGraphShift 0 (blochPhaseLift q) (U q)) = _
  exact (formGraphValue_shift _ _ _).trans hr.2

private theorem shiftedInversePMap_graph_iff_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (R : H →L[ℂ] H) (hi : Function.Injective R) (x y : H) :
    (x, y) ∈ (shiftedInversePMap R hi).graph ↔ R (x+y) = x := by
  rw [mem_shiftedInversePMap_graph]
  constructor
  · rintro ⟨f, hf, hy⟩
    have he : x + y = f := by rw [← hy]; abel
    rwa [he]
  · intro h
    exact ⟨x+y, h, by abel⟩

/-- Exact direct-integral graph equality for the unbounded operator.
Both sides use the actual self-adjoint realizations determined by the
closed forms. -/
theorem wholeSpaceOperator_graph_iff_ae_bloch (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) (x y : WholeSpaceL2) :
    (x,y) ∈ (wholeSpaceOperator A hA a ha hell).graph ↔
      ∀ᵐ q : Cell ∂volume,
        (periodicWholeSpaceBlochEquiv x q, periodicWholeSpaceBlochEquiv y q) ∈
          (realFibreOperator A hA a ha hell (blochPhaseLift q)).graph := by
  let B := periodicWholeSpaceBlochEquiv
  rw [wholeSpaceOperator, shiftedInversePMap_graph_iff_add, ← B.injective.eq_iff,
    wholeSpaceResolvent_bloch, map_add]
  have hae (p : Cell) : (B x p, B y p) ∈ (realFibreOperator A hA a ha hell (blochPhaseLift p)).graph ↔
      fibreResolvent A hA a ha hell (blochPhaseLift p) (B x p + B y p) = B x p := by
    rw [realFibreOperator, shiftedInversePMap_graph_iff_add]
  have hr := referenceResolventSection_ae A hA a ha hell (B x + B y)
  have hadd := Lp.coeFn_add (B x) (B y)
  constructor
  · intro h
    filter_upwards [hr, hadd] with q hq hs
    have he := congrArg (fun w : BlochPhaseL2 CellL2 => w q) h
    exact (hae q).mpr (by rw [← Pi.add_apply, ← hs, ← hq]; exact he)
  · intro h
    apply Lp.ext
    filter_upwards [h, hr, hadd] with q hq hrq hs
    rw [hrq, hs, Pi.add_apply]
    exact (hae q).mp hq

/-- Any omitted Bloch phase rules out the Euclidean operator eigenvalue. -/
theorem wholeSpaceOperator_omitted_of_bloch (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) (E : ℝ) (hmiss : ∃ k, ¬ Present A k E) :
    ¬ ∃ x : WholeSpaceL2, x ≠ 0 ∧ (x, (E : ℂ) • x) ∈ (wholeSpaceOperator A hA a ha hell).graph :=
  fun h => not_wholeSpaceWeakPresent A hA a ha hell E hmiss ((wholeSpaceOperator_present_iff A hA a ha hell E).mpr h)

end PeriodicAcoustic
