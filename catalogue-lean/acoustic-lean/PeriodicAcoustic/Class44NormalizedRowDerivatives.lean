import PeriodicAcoustic.Class44OmittedRowSnapshots

/-! The vertical derivative levels of the normalized physical profiles
are the continuous profiles used by the omitted row bound. -/

noncomputable section

open UnitAddTorus

namespace PeriodicAcoustic.Class44

private theorem iterate_coordinateDeriv_smooth (f : Cell → ℂ)
    (hf : SmoothPeriodicScalar f) (k : ℕ) :
    SmoothPeriodicScalar ((coordinateDeriv 2)^[k] f) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.coordinateDerivative 2

/-- The actual vertical derivative of a smooth profile, regarded as a
continuous function on the full axial and transverse cell. -/
def axialVerticalDerivativeProfile (f : Cell → ℂ) (hf : SmoothPeriodicScalar f) (k : ℕ) :
    C(Cell,ℂ) :=
  ⟨(coordinateDeriv 2)^[k] f, (iterate_coordinateDeriv_smooth f hf k).continuous⟩

theorem axialVerticalDerivativeProfile_apply (f : Cell → ℂ) (hf : SmoothPeriodicScalar f)
    (k : ℕ) (x : Cell) :
    axialVerticalDerivativeProfile f hf k x = ((coordinateDeriv 2)^[k] f) x := rfl

theorem axialVerticalDerivativeProfile_hasDerivAt (f : Cell → ℂ)
    (hf : SmoothPeriodicScalar f) (k : ℕ) (u X : UnitAddCircle) (t : ℝ) :
    HasDerivAt (fun v : ℝ => axialVerticalDerivativeProfile f hf k ![u,X,(v : UnitAddCircle)])
      (axialVerticalDerivativeProfile f hf (k+1) ![u,X,(t : UnitAddCircle)]) t := by
  let x : Cell := ![u,X,0]
  have hshift (v : ℝ) : x + coordinateShift 2 v = ![u,X,(v : UnitAddCircle)] := by
    funext i
    fin_cases i <;> simp [x,coordinateShift]
  simpa only [hshift,axialVerticalDerivativeProfile_apply,Function.iterate_succ_apply'] using
    (iterate_coordinateDeriv_smooth f hf k).hasDerivAt_translate x 2 t

end PeriodicAcoustic.Class44
