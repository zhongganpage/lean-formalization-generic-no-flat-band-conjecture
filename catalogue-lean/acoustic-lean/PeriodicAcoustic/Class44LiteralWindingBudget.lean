import PeriodicAcoustic.Class44DoubleOpticalWinding
import PeriodicAcoustic.Class44WindingRowPhaseBudget

/-! The Fourier square budget for the actual retained rows produced by
the two fixed optical changes of a literal Cartesian winding. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped ContDiff Topology

namespace PeriodicAcoustic.Class44

open Class39 Class41

attribute [local instance] circleHaarMeasureSpace

/-- This is the literal modewise budget for the physical row-envelope
family that enters the Class 44 averaged phase selection. -/
theorem exists_doubleOpticalWinding_omittedRowPhaseBudget
    {Jx : ℝ → ℝ} (Cx : AxialOpticalChart Jx)
    (hJx : Function.Periodic Jx 1) (hJxc : Continuous Jx) (hJxp : ∀ x, 0 < Jx x)
    (a₀ : ℝ → ℝ) (ha₀ : ContDiff ℝ ∞ a₀) (hper : Function.Periodic a₀ 1)
    (hpos : ∀ t, 0 < a₀ t)
    (β : UnitAddTorus (Fin 4) → ℝ) (hβ : ContDiff ℝ ∞ (β ∘ fastTorusProjection))
    (hMean : ∀ x : Cell, (∫ u : UnitAddCircle, β (fastCirclePoint x u)) = 0)
    {R : Type*} [Fintype R] (K : ℕ) (s : ℂ) (r m : R → ℤ)
    (d V : ℕ → Cell → ℝ) (hd : ∀ i, Continuous (d i)) (hV : ∀ i, Continuous (V i))
    (hEq :
      let D := fixedAxialOpticalDisplacement a₀ ha₀ hper hpos
      let J := axialProfile (opticalJacobian a₀ (fun _ => 1))
      let f := axialOpticalHalfDensity D.ψ J
      ∀ i,
        d i = axialOpticalTransportedProfile D.ψ J
          (firstOpticalTransport Cx (fun x : Cell => β (fastCirclePoint x (i • x 1)))) ∧
        V i = axialDensityCorrection (d i) f) :
    let e (i : ℕ) (a : R) :=
      layeredRowOnTwoCircles (omittedShellMatrixEnvelope K s (d i) (V i) (hd i) (hV i) (r a) (m a))
    ∃ (cap : ℕ → R → ℤ → ℝ) (mass : ℕ → ℤ → ℝ) (B : ℝ), 0 ≤ B ∧
      (∀ i a h, 0 ≤ cap i a h) ∧
      (∀ i a h x, ‖rowLastSymbol (rowFourierCoefficient (e i a) h) x‖ ≤ cap i a h) ∧
      (∀ i a h x, ‖scalarMomentum 2 (rowLastSymbol (rowFourierCoefficient (e i a) h)) x‖ ≤ cap i a h) ∧
      (∀ i h, 0 ≤ mass i h) ∧ (∀ i a h, (cap i a h)^2 ≤ mass i h) ∧
      (∀ i, Summable (mass i)) ∧ (∀ i, (∑' h, mass i h) ≤ B) ∧
      (∀ h, Tendsto (fun i => mass i h) atTop (𝓝 0)) := by
  let e (i : ℕ) (a : R) :=
    layeredRowOnTwoCircles (omittedShellMatrixEnvelope K s (d i) (V i) (hd i) (hV i) (r a) (m a))
  let wA (a : R) := omittedWindingPrincipalWeight K s (r a) (m a)
  let wU (a : R) := omittedWindingCorrectionWeight K (r a) (m a)
  obtain ⟨A,U,hA,hU,hMA,hMU,hh⟩ :=
    exists_doubleOpticalWinding_fastProfiles Cx a₀ ha₀ hper hpos β hβ hMean
  have hE (i : ℕ) (a : R) : opticalWindingRowSymbol Cx (wA a) (wU a) A U hA hU i = e i a := by
    obtain ⟨hdEq,hVEq⟩ := hEq i
    obtain ⟨hiA,hiU⟩ := hh i
    have hA' := hiA.trans hdEq.symm
    rw [← hdEq] at hiU
    exact opticalWindingRowSymbol_eq_omittedEnvelope Cx K s (r a) (m a) i A U hA hU
      (d i) (V i) (hd i) (hV i) hA' (hiU.trans hVEq.symm)
  simpa only [hE] using
    exists_opticalWindingRowSymbols_phaseBudget Cx hJx hJxc hJxp wA wU A U hA hU hMA hMU

end PeriodicAcoustic.Class44

