import PeriodicAcoustic.Class37SmoothNoFlat
import PeriodicAcoustic.Class37IndependentOpticalCharts

/-! Unconditional all-energy exclusion when a transverse periodic
coordinate map makes the principal matrix constant. -/

noncomputable section

open MeasureTheory Set Topology UnitAddTorus
open scoped BigOperators ContDiff

namespace PeriodicAcoustic.Class37

open Class31 Class35 Class43
attribute [local instance] circleHaarMeasureSpace

/-- The Class 37 no-flat theorem for transverse metrics flattened by
smooth inverse periodic displacement lifts with identity period increments. -/
theorem closedSlopeField_allEnergy_noFlat_of_product_chart
    (α : Cell → ℝ) (hs : SmoothPeriodicScalar (fun x => (α x : ℂ))) (hαpos : ∀ x, 0 < α x)
    (η ζ : Fin 2 → TransverseCell → ℝ)
    (hη : ∀ j, ContDiff ℝ ∞ (η j ∘ transverseTorusProjection))
    (hζ : ∀ j, ContDiff ℝ ∞ (ζ j ∘ transverseTorusProjection))
    (hl : Function.LeftInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (hr : Function.RightInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hGc : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : TransversePhase), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(z i*z j))
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hMsym : ∀ i j, M i j = M j i)
    {a : ℝ} (ha : 0 < a) (hell : ∀ z : TransversePhase, a*(z 0^2+z 1^2) ≤ transverseQuadratic M z)
    (hG : ∀ y i j, (∑ p, ∑ r, transverseDisplacementMatrix η y i p * G y p r *
      transverseDisplacementMatrix η y j r) = M i j) :
    ∃ R₀ > 0, ∀ R > R₀, ∀ (c : TransversePhase) (ψ : Cell → ℝ),
      TransverseFunction ψ → ContDiff ℝ ∞ (ψ ∘ torusProjection) → ∀ E : ℝ,
        ¬ Flat (closedSlopeField α (scaleTransverseTensor G R) c ψ) E := by
  have hG₀ (y : TransverseCell) (z : TransversePhase) : 0 ≤ ∑ i, ∑ j, G y i j*(z i*z j) := by
    by_cases hz : z = 0
    · simp [hz]
    · exact (hGpos y z hz).le
  exact closedSlopeField_allEnergy_noFlat_of_smooth_of_thinBand α hs hαpos G hGc hGsym hGpos
    (uniformTransverseThinBand_of_product_chart η ζ hη hζ hl hr G hGc hGsym hG₀ M hMsym ha hell hG)

/-- Independent, positive smooth transverse profiles give the literal
diagonal example with arbitrary contrast. -/
theorem closedSlopeField_allEnergy_noFlat_of_independent_optical
    (α : Cell → ℝ) (hs : SmoothPeriodicScalar (fun x => (α x : ℂ))) (hαpos : ∀ x, 0 < α x)
    (a : Fin 2 → UnitAddCircle → ℝ)
    (ha : ∀ j, ContDiff ℝ ∞ (fun t : ℝ => a j (t : UnitAddCircle))) (hpos : ∀ j t, 0 < a j t) :
    ∃ R₀ > 0, ∀ R > R₀, ∀ (c : TransversePhase) (ψ : Cell → ℝ),
      TransverseFunction ψ → ContDiff ℝ ∞ (ψ ∘ torusProjection) → ∀ E : ℝ,
        ¬ Flat (closedSlopeField α (scaleTransverseTensor (independentTransverseConductivity a) R) c ψ) E := by
  let G := independentTransverseConductivity a
  have hAc (j : Fin 2) : Continuous (a j) := by
    have hq : IsQuotientMap (fun x : ℝ => (x : UnitAddCircle)) :=
      QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap
    exact hq.continuous_iff.mpr (ha j).continuous
  have hGc (i j : Fin 2) : Continuous fun y => G y i j := by
    by_cases h : i = j
    · subst j
      simpa [G,independentTransverseConductivity,Matrix.diagonal_apply,Function.comp_def] using
        (hAc i).comp (continuous_apply i)
    · simpa [G,independentTransverseConductivity,Matrix.diagonal_apply,h] using
        (continuous_const : Continuous (fun _ : TransverseCell => (0 : ℝ)))
  have hGsym (y : TransverseCell) (i j : Fin 2) : G y i j = G y j i := by
    by_cases h : i = j <;> simp [G,independentTransverseConductivity,h,eq_comm]
  have hGpos (y : TransverseCell) (v : TransversePhase) (hv : v ≠ 0) :
      0 < ∑ i, ∑ j, G y i j*(v i*v j) := by
    have hv' : 0 < v 0^2+v 1^2 := by
      by_contra! h
      have h₀ : v 0 = 0 := by nlinarith [sq_nonneg (v 1)]
      have h₁ : v 1 = 0 := by nlinarith [sq_nonneg (v 0)]
      apply hv
      funext i
      fin_cases i <;> assumption
    let m := min (a 0 (y 0)) (a 1 (y 1))
    have hm : 0 < m := lt_min (hpos 0 _) (hpos 1 _)
    simp only [G,independentTransverseConductivity,Matrix.diagonal_apply,Fin.sum_univ_two,ite_true,
      show (0 : Fin 2) ≠ 1 by decide,show (1 : Fin 2) ≠ 0 by decide,ite_false,zero_mul,add_zero,zero_add,← pow_two]
    exact (mul_pos hm hv').trans_le (by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)))
  exact closedSlopeField_allEnergy_noFlat_of_smooth_of_thinBand α hs hαpos G hGc hGsym hGpos
    (uniformTransverseThinBand_of_independent_optical a ha hpos)

end PeriodicAcoustic.Class37
