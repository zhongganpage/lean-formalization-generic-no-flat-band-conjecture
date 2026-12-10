import PeriodicAcoustic.Class53GraphThresholdBridge
import PeriodicAcoustic.Class53ResolventSelfAdjoint

/-! The variational count of a weak graph pencil at a physical energy. -/

noncomputable section

open UnitAddTorus Matrix
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class53

attribute [local instance] circleHaarMeasureSpace

/-- Strict negativity of the quadratic graph pencil on a subspace. -/
def GraphPencilNegativeTrial {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (T : G →L[ℂ] G) (W : Submodule ℂ G) : Prop :=
  ∀ u ∈ W, u ≠ 0 → (inner ℂ u (T u)).re < 0

private theorem graphPencilNegativeTrial_iff_threshold
    {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V : G →L[ℂ] H) (A T : G →L[ℂ] G) (W : Submodule ℂ G)
    {p : ℝ} (hp : 0 < p)
    (hForm : ∀ u, (inner ℂ u (T u)).re = (inner ℂ u (A u)).re-p*‖V u‖^2) :
    GraphPencilNegativeTrial T W ↔ GraphThresholdNegativeTrial V A p⁻¹ W := by
  constructor <;> intro h u hu hne
  · apply (inv_mul_lt_iff₀ hp).mpr
    have he := h u hu hne
    rw [hForm] at he
    linarith only [he]
  · rw [hForm]
    have he := (inv_mul_lt_iff₀ hp).mp (h u hu hne)
    linarith only [he]

/-- The common spectral count of a compact physical resolvent is
attained on a finite graph trial and bounds all strict graph trials. -/
theorem exists_maximal_graphPencilNegativeTrial_of_resolvent_gap
    {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (V : G →L[ℂ] H) (A K T : G →L[ℂ] G) (hInv : A.comp K = 1)
    (hSym : A.toLinearMap.IsSymmetric) {a : ℝ} (ha : 0 ≤ a) (hA : ComplexCoercive A a)
    (hR : IsSelfAdjoint (graphThresholdResolvent V K))
    (hCompact : IsCompactOperator (graphThresholdResolvent V K))
    {p : ℝ} (hp : 0 < p)
    (hGap : p⁻¹ ∉ spectrum ℝ (graphThresholdResolvent V K))
    (hForm : ∀ u, (inner ℂ u (T u)).re = (inner ℂ u (A u)).re-p*‖V u‖^2) :
    let N := resolventThresholdCount p⁻¹ (graphThresholdResolvent V K)
    (∃ U : Submodule ℂ G, FiniteDimensional ℂ U ∧
      Module.finrank ℂ U = N ∧ GraphPencilNegativeTrial T U) ∧
    ∀ U : Submodule ℂ G, GraphPencilNegativeTrial T U → Module.finrank ℂ U ≤ N := by
  let R := graphThresholdResolvent V K
  let W := (resolventThresholdProjection p⁻¹ R).toLinearMap.range
  have hτ : 0 < p⁻¹ := inv_pos.mpr hp
  have : FiniteDimensional ℂ W :=
    resolventThresholdProjection_range_finiteDimensional hτ R hR hCompact hGap
  have hW : ThresholdNegativeTrial R p⁻¹ W :=
    resolventThresholdProjection_range_negativeTrial R hR hGap
  obtain ⟨U,hFinite,hDimension,hNeg⟩ :=
    exists_graphThresholdNegativeTrial_of_resolventTrial A K V hInv hτ W hW
  refine ⟨⟨U,hFinite,hDimension,(graphPencilNegativeTrial_iff_threshold V A T U hp hForm).mpr hNeg⟩,?_⟩
  intro U' hU'
  exact finrank_le_resolventThresholdCount_of_graphTrial A K V hInv hSym ha hA hR hCompact hτ hGap U'
    ((graphPencilNegativeTrial_iff_threshold V A T U' hp hForm).mp hU')

end PeriodicAcoustic.Class53
