import PeriodicAcoustic.WholeSpaceLinearCover

/-! Whole-space change of coordinates for two marked periodic fields.
The equality of the coefficients is checked on their physical lifts,
so their chosen marked cells may have different volumes. -/

noncomputable section

open MeasureTheory Filter Set
open scoped InnerProductSpace ComplexConjugate BigOperators ENNReal

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

namespace EuclideanLinearChart

def graph (J : EuclideanLinearChart) (u : wholeSpaceGraph) : wholeSpaceGraph :=
  wholeSpaceGraphOfData (J.compData (wholeSpaceGraphData u))
    (J.compData_mem_closedForm (wholeSpaceGraphData_mem u))

@[simp] theorem graphData_at (J : EuclideanLinearChart) (u : wholeSpaceGraph) :
    wholeSpaceGraphData (J.graph u) = J.compData (wholeSpaceGraphData u) :=
  wholeSpaceGraphData_ofData _ _

@[simp] theorem graphValue_at (J : EuclideanLinearChart) (u : wholeSpaceGraph) :
    wholeSpaceGraphValue (J.graph u) = J.compL2 (wholeSpaceGraphValue u) := by
  rw [← wholeSpaceGraphData_none,graphData_at,compData_value,wholeSpaceGraphData_none]

theorem graphLeftInverse (J : EuclideanLinearChart) :
    Function.LeftInverse (graph J.symm) J.graph := by
  intro u
  apply wholeSpaceGraphValue_injective
  simp only [graphValue_at]
  exact J.compL2_leftInverse _

theorem graphSurjective (J : EuclideanLinearChart) : Function.Surjective J.graph := by
  intro u
  exact ⟨graph J.symm u, (graphLeftInverse J.symm) u⟩

/-- The standard pushforward rule (B(Jx)=J A(x)J^{\mathsf T}), with
each torus-valued field evaluated at its own physical Euclidean lift. -/
def ConductivityRelation (J : EuclideanLinearChart) (A B : Field) : Prop :=
  ∀ x i j, B (torusProjection (J x)) i j =
    ∑ p, ∑ r, J (coordinateUnit p) i * A (torusProjection x) p r * J (coordinateUnit r) j

set_option maxHeartbeats 1000000 in
private theorem pairing_comp {J : EuclideanLinearChart} {A B : Field}
    (h : J.ConductivityRelation A B) (x : Phase) (v u : Fin 3 → ℂ) :
    pairing A (torusProjection x)
      (fun p => ∑ i, (J (coordinateUnit p) i : ℂ) * v i)
      (fun r => ∑ j, (J (coordinateUnit r) j : ℂ) * u j) =
    pairing B (torusProjection (J x)) v u := by
  have hc i j :
      (B (torusProjection (J x)) i j : ℂ) =
      ∑ p, ∑ r, (J (coordinateUnit p) i : ℂ) * (A (torusProjection x) p r : ℂ) *
        (J (coordinateUnit r) j : ℂ) := by exact_mod_cast h x i j
  simp only [pairing, hc, RCLike.inner_apply, Fin.sum_univ_three]
  simp only [map_add,map_mul,Complex.conj_ofReal]
  ring

private theorem compData_gradient_ae (J : EuclideanLinearChart)
    (F : WholeSpaceFormData) (p : Fin 3) :
    ∀ᵐ x ∂(volume : Measure Phase), J.compData F (some p) x =
      ∑ i : Fin 3, (J (coordinateUnit p) i : ℂ) * F (some i) (J x) := by
  rw [compData_gradient]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
      (fun i : Fin 3 => (J (coordinateUnit p) i : ℂ) • J.compL2 (F (some i))),
    ae_all_iff.mpr (fun i : Fin 3 => Lp.coeFn_smul (J (coordinateUnit p) i : ℂ) (J.compL2 (F (some i)))),
    ae_all_iff.mpr (fun i : Fin 3 => J.compL2_ae (F (some i)))] with x hsum hsmul hF
  simp only [hsum,Finset.sum_apply,hsmul,Pi.smul_apply,hF,smul_eq_mul]

theorem energyForm_comp {J : EuclideanLinearChart} {A B : Field}
    (h : J.ConductivityRelation A B) (hA : BoundedField A) (hB : BoundedField B)
    (G F : WholeSpaceFormData) :
    wholeSpaceEnergyForm A hA (J.compData G) (J.compData F) =
      (J.volumeRatio : ℂ) * wholeSpaceEnergyForm B hB G F := by
  let p (y : Phase) := pairing B (torusProjection y) (fun i => G (some i) y) (fun j => F (some j) y)
  have hp : (∫ x : Phase, p (J x)) = (J.volumeRatio : ℂ) * ∫ y : Phase, p y := by
    let mp : MeasurePreserving J (volume : Measure Phase)
        (ENNReal.ofReal J.volumeRatio • volume) := ⟨J.continuous.measurable,J.map_volume⟩
    rw [mp.integral_comp J.toHomeomorph.measurableEmbedding, integral_smul_measure,
      ENNReal.toReal_ofReal J.volumeRatio_pos.le, Complex.real_smul]
  rw [wholeSpaceEnergyForm_eq_integral,wholeSpaceEnergyForm_eq_integral,← hp]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (J.compData_gradient_ae G),
    ae_all_iff.mpr (J.compData_gradient_ae F)] with x hg hf
  simp only [hg,hf,p]
  exact pairing_comp h x _ _

private def WeakEuclideanEigenfunction (A : Field) (hA : BoundedField A) (E : ℝ) : Prop :=
  ∃ u : wholeSpaceGraph, wholeSpaceGraphValue u ≠ 0 ∧
    ∀ v : wholeSpaceGraph, wholeSpaceEnergyForm A hA (wholeSpaceGraphData v) (wholeSpaceGraphData u) =
      (E : ℂ) * inner ℂ (wholeSpaceGraphValue v) (wholeSpaceGraphValue u)

private theorem weakEuclideanEigenfunction_iff_flat (A : Field) (hA : BoundedField A)
    (a : ℝ) (ha : 0 < a) (hEll : RealElliptic A a) (E : ℝ) :
    WeakEuclideanEigenfunction A hA E ↔ Flat A E := by
  rw [flat_iff_wholeSpaceOperator_eigenvalue A hA a ha hEll E]
  constructor
  · rintro ⟨u,hu,he⟩
    refine ⟨wholeSpaceGraphValue u,hu,?_⟩
    apply (wholeSpaceOperator_mem_graph_iff_weak A hA a ha hEll _ _).mpr
    exact ⟨u,rfl,fun v => by rw [inner_smul_right,he]⟩
  · rintro ⟨x,hx,hr⟩
    obtain ⟨u,hu,h⟩ := (wholeSpaceOperator_mem_graph_iff_weak A hA a ha hEll _ _).mp hr
    exact ⟨u,hu.symm ▸ hx,fun v => by rw [h,hu,inner_smul_right]⟩

private theorem eigenfunction_comp_iff {J : EuclideanLinearChart} {A B : Field}
    (h : J.ConductivityRelation A B) (hA : BoundedField A) (hB : BoundedField B) (E : ℝ) :
    WeakEuclideanEigenfunction A hA E ↔ WeakEuclideanEigenfunction B hB E := by
  have hvol : (J.volumeRatio : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr J.volumeRatio_pos.ne'
  have hj : Function.Injective J.compL2 := J.compL2_leftInverse.injective
  have hj0 : J.compL2 0 = 0 := J.compL2L.map_zero
  constructor
  · rintro ⟨u,hu,he⟩
    obtain ⟨w,rfl⟩ := J.graphSurjective u
    refine ⟨w,?_ ,?_⟩
    · intro hz
      exact hu (by rw [graphValue_at,hz,hj0])
    · intro v
      specialize he (J.graph v)
      rw [graphData_at,graphData_at,energyForm_comp h hA hB,graphValue_at,graphValue_at,
        J.compL2_inner] at he
      apply mul_left_cancel₀ hvol
      rwa [mul_left_comm]
  · rintro ⟨u,hu,he⟩
    refine ⟨J.graph u,?_ ,?_⟩
    · rw [graphValue_at,← hj0]
      exact hj.ne hu
    · intro v
      obtain ⟨w,rfl⟩ := J.graphSurjective v
      rw [graphData_at,graphData_at,energyForm_comp h hA hB,graphValue_at,graphValue_at,
        J.compL2_inner,he]
      ring

/-- Passing between distinct marked period cells by a physical linear
change of coordinates preserves the exact set of flat energies. -/
theorem flat_iff_of_linear_cover {J : EuclideanLinearChart} {A B : Field}
    (h : J.ConductivityRelation A B) (hA : BoundedField A) (hB : BoundedField B)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hellA : RealElliptic A a) (hellB : RealElliptic B b)
    (E : ℝ) : Flat A E ↔ Flat B E := by
  rw [← weakEuclideanEigenfunction_iff_flat A hA a ha hellA,
    ← weakEuclideanEigenfunction_iff_flat B hB b hb hellB]
  exact eigenfunction_comp_iff h hA hB E

end EuclideanLinearChart
end PeriodicAcoustic
