import PeriodicAcoustic.Class39OpticalDensityPotential
import PeriodicAcoustic.AxialProductInvariance
import PeriodicAcoustic.UniformBoundedPotentialAxial

/-! The fixed optical transform leaves a bounded transverse potential
unchanged, and this multiplier preserves each axial Fourier sector. -/

noncomputable section

set_option maxHeartbeats 1500000

open Function MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff

namespace PeriodicAcoustic.Class39

open Class35 Class37 Class43
attribute [local instance] circleHaarMeasureSpace

theorem transversePotential_commutes_axial (V : Cell → ℝ) (hV : BoundedPotential V)
    (htrans : TransverseFunction V) (m : ℤ) (v : CellL2) :
    axialL2Projection m (potentialOperator V hV v) =
      potentialOperator V hV (axialL2Projection m v) := by
  have h : AxiallyInvariant (fun x _ _ => V x) := axiallyInvariant_of_independent _ (by
    intro x y hxy
    simp only [htrans x y hxy])
  unfold potentialOperator
  exact (fieldEntryCLM_commutes_axial _ _ h 0 0 m v).symm

/-- The exact real weak fibre after fixing the axial optical chart.
The transported axial coefficient and its scalar product-rule correction
are the only changes in the differential expression. -/
theorem axialOptical_stationary_presentWithPotential_iff_fixedPotential
    {j : ℝ → ℝ} {C : AxialOpticalChart j} {J : Cell → ℝ}
    (D : AxialOpticalDisplacement C J)
    (hJlift : ∀ y : Phase, J (torusProjection y) = j (y 0))
    (hjper : Function.Periodic j 1) (hJsmooth : ContDiff ℝ ∞ (J ∘ torusProjection))
    (hJpos : ∀ x, 0 < J x)
    (α : Cell → ℝ) (hα : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous (fun y => G y i j))
    (hGsym : ∀ y i j, G y i j = G y j i)
    (V₀ : Cell → ℝ) (hV₀ : BoundedPotential V₀) (htrans : TransverseFunction V₀) :
    let a := axialOpticalTransportedProfile D.ψ J α
    let f := axialOpticalHalfDensity D.ψ J
    let V := axialDensityCorrection a f
    ∃ hV : BoundedPotential V, ∀ (k : Phase) (E : ℝ),
      PresentWithPotential (stationaryField α G 0) (potentialOperator V₀ hV₀) k E ↔
        PresentWithPotential (stationaryField a G 0) (potentialOperator V hV+potentialOperator V₀ hV₀) k E := by
  dsimp only
  let a := axialOpticalTransportedProfile D.ψ J α
  let f := axialOpticalHalfDensity D.ψ J
  let V := axialDensityCorrection a f
  let B := stationaryField a G 0
  have ha := axialOpticalTransportedProfile_smooth D.ψ D.smooth_inverse J α hJsmooth hα
  have hf := axialOpticalHalfDensity_smooth D.ψ D.smooth_inverse J hJsmooth hJpos
  have hpos := axialOpticalHalfDensity_pos D.ψ J hJpos
  have hax := axialOpticalHalfDensity_axial D hJlift hjper
  let hV : BoundedPotential V := continuous_boundedPotential
    (Complex.continuous_re.comp (axialDensityCorrection_smooth a f ha hf hpos).continuous)
  have hb (i j : Fin 3) : Continuous (fun x => B x i j) :=
    stationaryField_continuous a G 0 (Complex.continuous_re.comp ha.continuous) hG i j
  have hsym := stationaryField_symmetric a G 0 hGsym
  have hcol (x : Cell) (i : Fin 3) : B x i 0 = if i = 0 then a x else 0 := by
    let M : Matrix (Fin 2) (Fin 2) ℝ := G (transversePoint x)
    change paddedTransverseMatrix (a x) M i 0 = _
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [paddedTransverseMatrix_zero_zero]
      simp
    · rw [paddedTransverseMatrix_succ_zero,ite_eq_right (Fin.succ_ne_zero i)]
  obtain ⟨hρ,htransport⟩ := axialOptical_stationary_potential_present_iff_weighted D α G V₀ hV₀ htrans
  refine ⟨hV,fun k E => (htransport E k).trans ?_⟩
  exact axialDensity_present_iff_addedPotential B hb hsym a f ha hf hax hpos hcol
    (displacementJacobian D.ψ) hρ (fun x => (axialOpticalHalfDensity_sq_eq_inverse_jacobian D hJpos x).symm) V₀ hV₀ k E

/-- The exact Class 39 fixed-chart normalization for any smooth
axial coefficient and any continuous symmetric transverse block. -/
theorem fixedAxialOptical_presentWithPotential_iff
    (a₀ : ℝ → ℝ) (ha₀ : ContDiff ℝ ∞ a₀) (hper : Periodic a₀ 1) (hpos : ∀ t, 0 < a₀ t)
    (α : Cell → ℝ) (hα : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous (fun y => G y i j))
    (hGsym : ∀ y i j, G y i j = G y j i)
    (V₀ : Cell → ℝ) (hV₀ : BoundedPotential V₀) (htrans : TransverseFunction V₀) :
    let D := fixedAxialOpticalDisplacement a₀ ha₀ hper hpos
    let J := axialProfile (opticalJacobian a₀ (fun _ => 1))
    let a := axialOpticalTransportedProfile D.ψ J α
    let f := axialOpticalHalfDensity D.ψ J
    let V := axialDensityCorrection a f
    ∃ hV : BoundedPotential V, ∀ (k : Phase) (E : ℝ),
      PresentWithPotential (stationaryField α G 0) (potentialOperator V₀ hV₀) k E ↔
        PresentWithPotential (stationaryField a G 0) (potentialOperator V hV+potentialOperator V₀ hV₀) k E := by
  let j := opticalJacobian a₀ (fun _ => 1)
  have hJper : Periodic j 1 := opticalJacobian_periodic a₀ (fun _ => 1) hper (fun _ => rfl)
  have hJpos : ∀ t, 0 < j t :=
    opticalJacobian_pos a₀ (fun _ => 1) ha₀.continuous continuous_const hpos (fun _ => zero_lt_one)
  have hJsm : ContDiff ℝ ∞ j :=
    opticalJacobian_smooth a₀ (fun _ => 1) ha₀ contDiff_const hpos (fun _ => zero_lt_one)
  exact axialOptical_stationary_presentWithPotential_iff_fixedPotential (fixedAxialOpticalDisplacement a₀ ha₀ hper hpos)
    (axialProfile_lift j hJper) hJper (axialProfile_smooth j hJper hJsm) (axialProfile_positive j hJpos)
    α hα G hG hGsym V₀ hV₀ htrans

end PeriodicAcoustic.Class39

