import PeriodicAcoustic.WholeSpacePotentialKernel
import PeriodicAcoustic.WholeSpaceLinearCovariance

/-! A physical linear change of cell transports the bounded periodic
potential by composition. Flatness is preserved at the same energy. -/

noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace

namespace PeriodicAcoustic.EuclideanLinearChart

/-- The pulled-back whole-space potential agrees as a multiplication operator. -/
theorem potentialMultiplier_comp (J : EuclideanLinearChart)
    (V W : Cell → ℝ) (hV : BoundedPotential V) (hW : BoundedPotential W)
    (h : ∀ x, V (torusProjection x) = W (torusProjection (J x))) (u : WholeSpaceL2) :
    wholeSpacePotentialMultiplier V hV (J.compL2 u) =
      J.compL2 (wholeSpacePotentialMultiplier W hW u) := by
  apply Lp.ext
  have hw := J.quasiMeasurePreserving.ae (wholeSpacePotentialMultiplier_ae W hW u)
  filter_upwards [wholeSpacePotentialMultiplier_ae V hV (J.compL2 u), J.compL2_ae u,
    J.compL2_ae (wholeSpacePotentialMultiplier W hW u), hw] with x hv hu hj hwx
  rw [hv,hu,hj,hwx,h x]

private theorem eigenfunctionWithPotential_comp_iff {J : EuclideanLinearChart} {A B : Field}
    (h : J.ConductivityRelation A B) (hA : BoundedField A) (hB : BoundedField B)
    (V W : Cell → ℝ) (hV : BoundedPotential V) (hW : BoundedPotential W)
    (hVW : ∀ x, V (torusProjection x) = W (torusProjection (J x))) (E : ℝ) :
    WholeSpaceWeakPresentWithPotential A hA V hV E ↔
      WholeSpaceWeakPresentWithPotential B hB W hW E := by
  have hvol : (J.volumeRatio : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr J.volumeRatio_pos.ne'
  have hj : Function.Injective J.compL2 := J.compL2_leftInverse.injective
  have hj0 : J.compL2 0 = 0 := J.compL2L.map_zero
  constructor
  · rintro ⟨u,hu,he⟩
    obtain ⟨w,rfl⟩ := J.graphSurjective u
    refine ⟨w,fun hz => hu (by rw [graphValue_at,hz,hj0]),fun v => ?_⟩
    specialize he (J.graph v)
    rw [graphData_at,graphData_at,energyForm_comp h hA hB,graphValue_at,graphValue_at,
      potentialMultiplier_comp J V W hV hW hVW,J.compL2_inner,J.compL2_inner,← mul_add] at he
    apply mul_left_cancel₀ hvol
    rwa [mul_left_comm]
  · rintro ⟨u,hu,he⟩
    refine ⟨J.graph u,?_,fun v => ?_⟩
    · rw [graphValue_at,← hj0]
      exact hj.ne hu
    · obtain ⟨w,rfl⟩ := J.graphSurjective v
      rw [graphData_at,graphData_at,energyForm_comp h hA hB,graphValue_at,graphValue_at,
        potentialMultiplier_comp J V W hV hW hVW,J.compL2_inner,J.compL2_inner,← mul_add,he]
      ring

/-- The two marked cells can differ in volume. Agreement of the conductivity
and potential on their physical lifts preserves flatness exactly. -/
theorem flatWithPotential_iff_of_linear_cover {J : EuclideanLinearChart} {A B : Field}
    (h : J.ConductivityRelation A B) (hA : BoundedField A) (hB : BoundedField B)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hellA : RealElliptic A a) (hellB : RealElliptic B b)
    (V W : Cell → ℝ) (hV : BoundedPotential V) (hW : BoundedPotential W)
    (hVW : ∀ x, V (torusProjection x) = W (torusProjection (J x))) (E : ℝ) :
    (∀ k : Phase, PresentWithPotential A (potentialOperator V hV) k E) ↔
      ∀ k : Phase, PresentWithPotential B (potentialOperator W hW) k E := by
  rw [flatWithPotential_iff_wholeSpaceWeakPresent A hA a ha hellA V hV E,
    flatWithPotential_iff_wholeSpaceWeakPresent B hB b hb hellB W hW E]
  exact eigenfunctionWithPotential_comp_iff h hA hB V W hV hW hVW E

end PeriodicAcoustic.EuclideanLinearChart
