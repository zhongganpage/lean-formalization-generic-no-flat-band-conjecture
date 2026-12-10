import PeriodicAcoustic.Class120CoordinateApproximation
import PeriodicAcoustic.EffectiveCoefficientSpectralBoxes

/-! Effective nullity of exceptional vectors in rationally presented
fixed-mean Fourier coefficient spaces. -/

open MeasureTheory Set

namespace PeriodicAcoustic.RationalFourierArrayFamily

open EffectiveCoefficients

variable {n : ℕ}

/-- Explicit rational tensor and error codes give effective good windows
in every rationally presented fixed-mean finite Fourier space. -/
theorem hasEffectiveGoodWindows (F : RationalFourierArrayFamily (Fin n)) : F.toFourier.HasEffectiveGoodWindows := by
  refine hasEffectiveGoodWindows_of_coefficientBoxName (rationalCoordinateBoxName F)
    (fun v => (F.toFourier.tensor v).field) F.toFourier.admissible
    (fun v => (F.toFourier.tensor v).field_continuous)
    (fun v => (F.toFourier.tensor v).field_symmetric)
    (fun l u q _ h => F.tensorAt_box_error l u q h) ?_ ?_
  · intro v hv η hη
    obtain ⟨l,u,q,hvbox,_,_,hηbox⟩ := F.exists_small_box F.toFourier.admissible_open hv hη
    exact ⟨l,u,q,hvbox,hηbox⟩
  · intro v hv
    exact (positiveField_iff_uniform (F.toFourier.tensor v).field_continuous).mp hv

/-- Each admissible flat coefficient vector belongs to an effectively
closed Lebesgue-null set. -/
theorem exists_effectivelyClosed_null_of_flat (F : RationalFourierArrayFamily (Fin n))
    {v : Fin n → ℝ} (hv : v ∈ F.toFourier.admissible) {E : ℝ}
    (hf : Flat (F.toFourier.tensor v).field E) :
    ∃ C, EffectivelyClosed C ∧ volume C = 0 ∧ v ∈ C :=
  F.toFourier.exists_effectivelyClosed_null_of_flat F.hasEffectiveGoodWindows hv hf

/-- Every admissible Kurtz-random vector in these fixed-mean Fourier
coordinates excludes flat bands at all energies. -/
theorem noFlatOn_of_kurtzRandom (F : RationalFourierArrayFamily (Fin n))
    {v : Fin n → ℝ} (hv : v ∈ F.toFourier.admissible) (hr : KurtzRandom v) :
    NoFlatOn (F.toFourier.tensor v).field univ :=
  F.toFourier.noFlat_of_kurtzRandom_of_effectiveGoodWindows F.hasEffectiveGoodWindows hv hr

end PeriodicAcoustic.RationalFourierArrayFamily
