import PeriodicAcoustic.Class44AxialRowAverageSmooth
import PeriodicAcoustic.Class44AverageMatrixPhase

/-! Weighted axial integrals describe the exact omitted physical row. -/

noncomputable section

open UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class44

open Class37 Class39 Class43

/-- Apply the omitted-pair row operation to complex axial profiles. -/
def omittedPairLevel (N : ℕ) (s : ℂ) (f g : C(Cell, ℂ)) (r m : ℤ) :
    C(UnitAddCircle × UnitAddCircle, ℂ) :=
  if IsOmittedAxialPair N r m then
    (class39ShiftedAxialMomentum s r * class39ShiftedAxialMomentum s m) •
      axialWeightedRow (fourier (-(r-m))) f + axialWeightedRow (fourier (-(r-m))) g
  else 0

theorem layeredOmittedPairRow_eq_omittedPairLevel
    (N : ℕ) (s : ℂ) (d U : Cell → ℝ) (hd : Continuous d) (hU : Continuous U) (r m : ℤ) :
    layeredOmittedPairRow N s d U hd hU r m =
      omittedPairLevel N s
        ⟨fun x => (d x : ℂ), Complex.continuous_ofReal.comp hd⟩
        ⟨fun x => (U x : ℂ), Complex.continuous_ofReal.comp hU⟩ r m := by
  apply ContinuousMap.ext
  intro y
  change omittedShellMatrixEnvelope N s d U hd hU r m ![y.1,y.2] = _
  unfold omittedShellMatrixEnvelope omittedPairLevel
  split_ifs <;> rfl

/-- The exact omitted row is smooth if its two physical coefficient
profiles have smooth periodic lifts. -/
theorem layeredOmittedPairRow_smooth
    (N : ℕ) (s : ℂ) (d U : Cell → ℝ) (hd : Continuous d) (hU : Continuous U) (r m : ℤ)
    (hds : SmoothPeriodicScalar (fun x => (d x : ℂ)))
    (hUs : SmoothPeriodicScalar (fun x => (U x : ℂ))) :
    SmoothPeriodicScalar (rowTransverseSymbol (layeredOmittedPairRow N s d U hd hU r m)) := by
  rw [layeredOmittedPairRow_eq_omittedPairLevel]
  unfold omittedPairLevel
  split_ifs
  · have hd' := rowTransverseSymbol_axialWeightedRow_smooth
      (fourier (-(r-m))) ⟨fun x => (d x : ℂ),Complex.continuous_ofReal.comp hd⟩ hds
    have hU' := rowTransverseSymbol_axialWeightedRow_smooth
      (fourier (-(r-m))) ⟨fun x => (U x : ℂ),Complex.continuous_ofReal.comp hU⟩ hUs
    exact (contDiff_const.mul hd').add hU'
  · exact contDiff_const

end PeriodicAcoustic.Class44
