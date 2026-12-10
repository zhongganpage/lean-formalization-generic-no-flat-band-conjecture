import PeriodicAcoustic.Class37AxialSliceBlock

/-! Physical matrix entries with an axial factor and a transverse
factor have exact, separated Fourier-row pairings. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Class69

open Class35 Class37 Class43

attribute [local instance] circleHaarMeasureSpace

/-- The actual separated scalar profile in unit-cell marking. -/
def separatedCellProfile (a : UnitAddCircle → ℝ) (v : TransverseCell → ℝ) (x : Cell) :=
  a (x 0)*v (transversePoint x)

theorem separatedCellProfile_continuous {a : UnitAddCircle → ℝ} {v : TransverseCell → ℝ}
    (ha : Continuous a) (hv : Continuous v) : Continuous (separatedCellProfile a v) :=
  (ha.comp (continuous_apply 0)).mul (hv.comp (continuous_pi fun j => continuous_apply j.succ))

theorem separatedCellProfile_axialSlice (a : UnitAddCircle → ℝ) (v : TransverseCell → ℝ)
    (y : TransverseCell) (l : ℤ) :
    axialSliceFourierCoeff (separatedCellProfile a v) y l =
      fourierCoeff (fun t => (a t:ℂ)) l * (v y:ℂ) := by
  have he (t : UnitAddCircle) : transversePoint (axialCirclePoint t y) = y := by
    funext j
    rfl
  have h : (fun t => (separatedCellProfile a v (axialCirclePoint t y):ℂ)) =
      fun t => (v y:ℂ)*(a t:ℂ) := by
    funext t
    simp only [separatedCellProfile,axialCirclePoint,Fin.cases_zero,he,Complex.ofReal_mul]
    exact mul_comm _ _
  unfold axialSliceFourierCoeff
  rw [h,fourierCoeff.const_mul,mul_comm]

/-- The transverse mass pairing is a sesquilinear form using the
original marked measure and the given real density. -/
def transverseWeightedPair (v : TransverseCell → ℝ) (f g : TransverseL2) : ℂ :=
  ∫ y : TransverseCell, (v y:ℂ)*(conj (f y)*g y)

theorem separatedMultiplier_pair_eq_rows (a : UnitAddCircle → ℝ) (v : TransverseCell → ℝ)
    (ha : Continuous a) (hv : Continuous v)
    {r m : ℤ} {f g : CellL2} (hf : AxialL2SupportedOn ({r}:Set ℤ) f)
    (hg : AxialL2SupportedOn ({m}:Set ℤ) g) :
    inner ℂ f (axialProfileMultiplier (separatedCellProfile a v)
      (separatedCellProfile_continuous ha hv) g) =
      fourierCoeff (fun t => (a t:ℂ)) (r-m) *
        transverseWeightedPair v (transverseSectorForcing r f) (transverseSectorForcing m g) := by
  rw [axialProfileMultiplier_pair_eq_slice _ _ hf hg]
  simp only [separatedCellProfile_axialSlice,transverseWeightedPair,mul_assoc]
  rw [integral_const_mul]

/-- The same row identity applies to a physical matrix entry with this
literal factorization. -/
theorem separatedFieldEntry_pair_eq_rows (A : Field) (hA : BoundedField A) (i j : Fin 3)
    (a : UnitAddCircle → ℝ) (v : TransverseCell → ℝ) (ha : Continuous a) (hv : Continuous v)
    (hEntry : ∀ x, A x i j = separatedCellProfile a v x)
    {r m : ℤ} {f g : CellL2} (hf : AxialL2SupportedOn ({r}:Set ℤ) f)
    (hg : AxialL2SupportedOn ({m}:Set ℤ) g) :
    inner ℂ f (fieldEntryCLM A hA i j g) =
      fourierCoeff (fun t => (a t:ℂ)) (r-m) *
        transverseWeightedPair v (transverseSectorForcing r f) (transverseSectorForcing m g) := by
  let α := separatedCellProfile a v
  let hα := separatedCellProfile_continuous ha hv
  have hEq : fieldEntryCLM A hA i j g = axialProfileMultiplier α hα g := by
    apply Lp.ext
    filter_upwards [fieldEntryCLM_ae A hA i j g,
      fieldEntryCLM_ae (fun x _ _ => α x) (continuous_boundedField (fun _ _ => hα)) 0 0 g]
      with x hx hy
    change (axialProfileMultiplier α hα g) x = (α x:ℂ)*g x at hy
    rw [hx,hy,hEntry]
  rw [hEq]
  exact separatedMultiplier_pair_eq_rows a v ha hv hf hg

end PeriodicAcoustic.Class69
