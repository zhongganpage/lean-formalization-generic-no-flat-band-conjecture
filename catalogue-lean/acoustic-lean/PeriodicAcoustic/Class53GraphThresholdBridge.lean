import PeriodicAcoustic.Class53ResolventGraphTrials

/-! The two exact graph/physical trial maps preserve finite trial
dimensions and identify the maximal negative count. -/

noncomputable section

open scoped InnerProductSpace

namespace PeriodicAcoustic.Class53

variable {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace G] [CompleteSpace H]

/-- The physical sandwich obtained from the inverse shifted weak form. -/
def graphThresholdResolvent (V : G →L[ℂ] H) (K : G →L[ℂ] G) : H →L[ℂ] H :=
  V.comp (K.comp V.adjoint)

/-- A strict physical trial has a weak graph lift of the same finite dimension. -/
theorem exists_graphThresholdNegativeTrial_of_resolventTrial
    (A K : G →L[ℂ] G) (V : G →L[ℂ] H) (hInv : A.comp K = 1)
    {τ : ℝ} (hτ : 0 < τ) (W : Submodule ℂ H) [FiniteDimensional ℂ W]
    (hW : ThresholdNegativeTrial (graphThresholdResolvent V K) τ W) :
    ∃ U : Submodule ℂ G, FiniteDimensional ℂ U ∧
      Module.finrank ℂ U = Module.finrank ℂ W ∧ GraphThresholdNegativeTrial V A τ U := by
  let J : W →ₗ[ℂ] G := ((K.comp V.adjoint).comp W.subtypeL).toLinearMap
  have hJ (x : W) (hx : x ≠ 0) : τ * (inner ℂ (J x) (A (J x))).re < ‖V (J x)‖ ^ 2 :=
    resolventThresholdNegative_to_graph V A K hInv hτ x
      (hW x x.property (fun h => hx (Subtype.ext h)))
  have hinj : Function.Injective J := by
    apply (injective_iff_map_eq_zero J).mpr
    intro x hx
    by_contra hne
    have h := hJ x hne
    simp [hx] at h
  refine ⟨J.range, LinearMap.finiteDimensional_range J,
    (LinearEquiv.ofInjective J hinj).finrank_eq.symm, ?_⟩
  rintro _ ⟨x, rfl⟩ hu
  exact hJ x (fun h => hu (by rw [h, map_zero]))

/-- The compact physical threshold rank bounds the dimension of every
strict negative graph trial. -/
theorem finrank_le_resolventThresholdCount_of_graphTrial
    (A K : G →L[ℂ] G) (V : G →L[ℂ] H) (hInv : A.comp K = 1)
    (hA : A.toLinearMap.IsSymmetric) {c : ℝ} (hc : 0 ≤ c) (hCoer : ComplexCoercive A c)
    (hR : IsSelfAdjoint (graphThresholdResolvent V K))
    (hcpt : IsCompactOperator (graphThresholdResolvent V K)) {τ : ℝ} (hτ : 0 < τ)
    (hgap : τ ∉ spectrum ℝ (graphThresholdResolvent V K))
    (W : Submodule ℂ G) (hW : GraphThresholdNegativeTrial V A τ W) :
    Module.finrank ℂ W ≤ resolventThresholdCount τ (graphThresholdResolvent V K) := by
  let J : W →ₗ[ℂ] H := (V.comp W.subtypeL).toLinearMap
  have hJ (x : W) (hx : x ≠ 0) :
      τ * ‖J x‖ ^ 2 < (inner ℂ (J x) (graphThresholdResolvent V K (J x))).re := by
    have hX : (x : G) ≠ 0 := fun h => hx (Subtype.ext h)
    exact graphThresholdNegative_to_resolvent V A K hInv hA hc hCoer hτ x (hW x x.property hX)
  have hinj : Function.Injective J := by
    apply (injective_iff_map_eq_zero J).mpr
    intro x hx
    by_contra hne
    have h := hJ x hne
    simp [hx] at h
  have htrial : ThresholdNegativeTrial (graphThresholdResolvent V K) τ J.range := by
    rintro _ ⟨x, rfl⟩ hx
    exact hJ x (fun h => hx (by rw [h, map_zero]))
  rw [(LinearEquiv.ofInjective J hinj).finrank_eq]
  exact finrank_le_resolventThresholdCount_of_negativeTrial _ hR hcpt hτ hgap _ htrial

end PeriodicAcoustic.Class53
