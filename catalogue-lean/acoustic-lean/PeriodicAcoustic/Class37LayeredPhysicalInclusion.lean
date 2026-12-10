import PeriodicAcoustic.Class37LayeredOpticalWeakFibre

/-! Include a physical transverse eigenvalue in the normalized layered
weak fibre. Zero auxiliary axial stiffness is allowed. -/

noncomputable section

open UnitAddTorus
open scoped ContDiff InnerProductSpace

namespace PeriodicAcoustic.Class37

open Class35 Class43

attribute [local instance] circleHaarMeasureSpace

/-- A transverse weak eigenvector lifts to a full stationary weak
eigenvector at zero axial phase, without a gap hypothesis. -/
theorem stationaryField_present_of_transverseWeakPresent
    (α : Cell → ℝ) (hα : Continuous α) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j)
    (hSym : ∀ y i j, G y i j = G y j i)
    (b : TransversePhase) (E : ℝ) (h : TransverseWeakPresent G b E) :
    Present (stationaryField α G 0) (linkedPhase b 0 0) E := by
  let A := stationaryField α G 0
  let k := linkedPhase b 0 0
  have hA := continuous_boundedField (stationaryField_continuous α G 0 hα hG)
  have hsym := stationaryField_symmetric α G 0 hSym
  have hp := (stationary_axialMean_iff_transverse α G b 0 E).mpr
    ((transversePresent_iff_transverseWeakPresent G hG b E).mpr h)
  obtain ⟨u,hu,hfixed,htest⟩ := hp
  let W : CellL2 →L[ℂ] CellL2 := (0 : CellL2 →L[ℂ] CellL2)-(E : ℂ) • 1
  let L := complexPencilWithPotential A hA 0 W (fun j => (k j : ℂ))
  have hk : ∀ i ∈ ({0} : Finset (Fin 3)), k i = 0 := by
    intro i hi
    rw [Finset.mem_singleton] at hi
    subst i
    rfl
  have hcomm (u : formGraph 0) :
      L (passiveMeanGraph {0} 0 u) = passiveMeanGraph {0} 0 (L u) :=
    (stationaryField_passiveFourierSolenoidal α G 0).weightedPencil_passiveMean_reduce hA hsym
      hk 0 1 E (by simp) (by simp) u
  have hLfixed : passiveMeanGraph {0} 0 (L u) = L u := by rw [← hcomm,hfixed]
  have hz := sub_eq_zero.mpr (htest (L u) hLfixed)
  rw [← inner_weightedPencil_realPhase A hA 0 1 k E] at hz
  have hweighted : PresentWithPotentialAndMass A 0 1 k E :=
    (presentWithPotentialAndMass_iff A 0 1 k E).mpr
      ((presentWithPotential_iff_real_pencil A hA W 0 k).mpr ⟨u,hu,inner_self_eq_zero.mp hz⟩)
  simpa only [PresentWithPotentialAndMass,Present,zero_apply,inner_zero_right,add_zero,
    one_apply_eq_self] using hweighted

private theorem circleContinuous {f : UnitAddCircle → ℝ}
    (hf : ContDiff ℝ ∞ (fun t : ℝ => f (t : UnitAddCircle))) : Continuous f :=
  QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr hf.continuous

/-- Every physical layered transverse incidence is present in the
fixed-mass normalized model. Zero auxiliary stiffness makes all
auxiliary axial labels immaterial for channel extraction. -/
theorem exists_layeredOptical_fixedMass_of_transverseWeakPresent (B J F : UnitAddCircle → ℝ)
    (hB : ContDiff ℝ ∞ (fun t : ℝ => B (t : UnitAddCircle)))
    (hJ : ContDiff ℝ ∞ (fun t : ℝ => J (t : UnitAddCircle)))
    (hF : ContDiff ℝ ∞ (fun t : ℝ => F (t : UnitAddCircle)))
    (hFpos : ∀ z, 0 < F z) :
    ∃ (a V : UnitAddCircle → ℝ) (hV : Continuous V),
      ContDiff ℝ ∞ (fun t : ℝ => a (t : UnitAddCircle)) ∧
      Continuous a ∧
      (∀ c : ℝ, (∀ z, c ≤ layeredPerpendicularConductivity B J F z) → ∀ z, c ≤ a z) ∧
      (∀ c : ℝ, (∀ z, layeredPerpendicularConductivity B J F z ≤ c) → ∀ z, a z ≤ c) ∧
      0 < layeredOpticalStrength F ∧
      ∀ (b : TransversePhase) (E : ℝ), TransverseWeakPresent (layeredTransverseMatrix B J F) b E →
        PresentWithPotential
          (layeredOpticalPaddedField a 0 (layeredMeanSlope J F) (layeredOpticalStrength F))
          (potentialOperator (fun x : Cell => V (x 2))
            (continuous_boundedPotential (hV.comp (continuous_apply 2)))) (linkedPhase b 0 0) E := by
  obtain ⟨a,V,hV,ha,hac,hlo,hhi,hstrength,h⟩ := exists_layeredOptical_fixedMass_weakFibre B J F hB hJ hF hFpos
  have hp : Continuous (fun y : TransverseCell => y 1) := continuous_apply 1
  have hG (i j : Fin 2) : Continuous fun y => layeredTransverseMatrix B J F y i j := by
    fin_cases i <;> fin_cases j
    · exact (circleContinuous hB).comp hp
    · exact (circleContinuous hJ).comp hp
    · exact (circleContinuous hJ).comp hp
    · exact (circleContinuous hF).comp hp
  have hs (y : TransverseCell) (i j : Fin 2) :
      layeredTransverseMatrix B J F y i j = layeredTransverseMatrix B J F y j i := by
    fin_cases i <;> fin_cases j <;> rfl
  refine ⟨a,V,hV,ha,hac,hlo,hhi,hstrength,fun b E hb => ?_⟩
  exact (h 0 (linkedPhase b 0 0) E).mp
    (stationaryField_present_of_transverseWeakPresent 0 continuous_const _ hG hs b E hb)

end PeriodicAcoustic.Class37
