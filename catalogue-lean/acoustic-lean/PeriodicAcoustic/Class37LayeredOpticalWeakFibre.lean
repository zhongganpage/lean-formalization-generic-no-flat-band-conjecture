import PeriodicAcoustic.Class37LayeredWeakTransport

/-! The literal fixed-mass weak fibre associated with a layered
transverse material. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped ContDiff Matrix

namespace PeriodicAcoustic.Class37

open Class43

attribute [local instance] circleHaarMeasureSpace

/-- Embed the normalized layered tensor without introducing cross terms
in the auxiliary axial coordinate. -/
def layeredOpticalPaddedField (a : UnitAddCircle → ℝ) (a₀ m σ : ℝ) : Field :=
  fun x => paddedTransverseMatrix a₀ (layeredOpticalMatrix a m σ (transversePoint x))

theorem layeredOpticalPaddedField_entries (a : UnitAddCircle → ℝ) (a₀ m σ : ℝ) (x : Cell) :
    layeredOpticalPaddedField a a₀ m σ x =
      !![a₀,0,0;0,a (x 2)+σ*m^2,σ*m;0,σ*m,σ] := by
  funext i j
  unfold layeredOpticalPaddedField
  refine Fin.cases (fun j => ?_) (fun i j => ?_) i j
  · refine Fin.cases ?_ (fun p => ?_) j
    · rw [paddedTransverseMatrix_zero_zero]
      rfl
    · rw [paddedTransverseMatrix_zero_succ]
      fin_cases p <;> rfl
  · refine Fin.cases ?_ (fun p => ?_) j
    · rw [paddedTransverseMatrix_succ_zero]
      fin_cases i <;> rfl
    · rw [paddedTransverseMatrix_succ_succ]
      fin_cases i <;> fin_cases p <;> rfl

private def lastCoordinateSection (z : UnitAddCircle) : Cell := ![0,0,z]

private theorem continuous_lastCoordinateSection : Continuous lastCoordinateSection := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const
  · exact continuous_const
  · exact continuous_id

private theorem continuous_circleProfile_of_smooth_lift {f : UnitAddCircle → ℝ}
    (hf : ContDiff ℝ ∞ (fun t : ℝ => f (t : UnitAddCircle))) : Continuous f :=
  QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr hf.continuous

/-- The layered optical transform gives one bounded continuous
potential at every phase and energy. The potential, the normalized
coefficient and the transverse marking are independent of the
auxiliary axial stiffness. -/
theorem exists_layeredOptical_fixedMass_weakFibre (B J F : UnitAddCircle → ℝ)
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
      ∀ (a₀ : ℝ) (k : Phase) (E : ℝ),
        Present (stationaryField (fun _ => a₀) (layeredTransverseMatrix B J F) 0) k E ↔
          PresentWithPotential
            (layeredOpticalPaddedField a a₀ (layeredMeanSlope J F) (layeredOpticalStrength F))
            (potentialOperator (fun x : Cell => V (x 2))
              (continuous_boundedPotential (hV.comp (continuous_apply 2)))) k E := by
  obtain ⟨η,ζ,a,hη,hζ,hl,hr,ha,haLo,haHi,hσ,hG,hDep⟩ :=
    exists_layeredOpticalChart B J F hB hJ hF hFpos
  let m := layeredMeanSlope J F
  let σ := layeredOpticalStrength F
  let f := transverseDensityFactor ζ
  let W := layeredDensityPotential σ f
  let V := W ∘ lastCoordinateSection
  obtain ⟨hfPos,hf⟩ := transverseDensityFactor_positive_smooth η ζ hη hζ hr
  have haCont := continuous_circleProfile_of_smooth_lift ha
  have hW := layeredDensityPotential_continuous σ f hf hfPos
  have hV := hW.comp continuous_lastCoordinateSection
  have hW_eq (x : Cell) : W x = V (x 2) := layeredDensityPotential_depends_last σ f hDep x _
    (by simp [lastCoordinateSection])
  refine ⟨a,V,hV,ha,haCont,haLo,haHi,hσ,fun a₀ k E => ?_⟩
  let P := layeredOpticalPaddedField a a₀ m σ
  have hP (x : Cell) : P x = !![a₀,0,0;0,a (x 2)+σ*m^2,σ*m;0,σ*m,σ] :=
    layeredOpticalPaddedField_entries a a₀ m σ x
  have hPc (i j : Fin 3) : Continuous fun x => P x i j := by
    simp_rw [hP]
    fin_cases i <;> fin_cases j <;> simp <;> try exact continuous_const
    exact (haCont.comp (show Continuous (fun x : Cell => x 2) from continuous_apply 2)).add
      continuous_const
  have hSym (x : Cell) (i j : Fin 3) : P x i j = P x j i := by
    rw [hP]
    fin_cases i <;> fin_cases j <;> simp
  have hCol (x : Cell) (i : Fin 3) : P x i 2 = P 0 i 2 := by
    rw [hP,hP]
    fin_cases i <;> simp
  have hPσ : P 0 2 2 = σ := by simp [hP]
  obtain ⟨hρ,hTransport⟩ := transverseProductDisplacement_present_iff_variable_weighted η ζ hη hζ hl hr
    (layeredTransverseMatrix B J F) (layeredOpticalMatrix a m σ) hG a₀
  let ρ := displacementJacobian (transverseProductDisplacement ζ)
  have hDensity := layeredDensity_present_iff_fixedPotential P hPc hSym hCol f hf hfPos hDep ρ hρ
    (fun x => (transverseDensityFactor_sq ζ x).symm) k E
  have hVop :
      potentialOperator (layeredDensityPotential (P 0 2 2) f) (continuous_boundedPotential
        (layeredDensityPotential_continuous (P 0 2 2) f hf hfPos)) =
      potentialOperator (fun x : Cell => V (x 2))
        (continuous_boundedPotential (hV.comp (continuous_apply 2))) := by
    apply ContinuousLinearMap.ext
    intro u
    apply Lp.ext
    filter_upwards [potentialOperator_ae (layeredDensityPotential (P 0 2 2) f) _ u,
      potentialOperator_ae (fun x : Cell => V (x 2)) _ u] with x hx hx'
    rw [hx,hx',hPσ]
    change (W x : ℂ)*u x = _
    rw [hW_eq x]
  rw [hVop] at hDensity
  exact (hTransport E k).trans hDensity

end PeriodicAcoustic.Class37
