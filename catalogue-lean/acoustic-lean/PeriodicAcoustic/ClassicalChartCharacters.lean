import PeriodicAcoustic.FourierChartPullback
import PeriodicAcoustic.SmoothPeriodicScalar

/-! Classical shifted derivatives give the character tests for coordinate pullbacks. -/

noncomputable section

open MeasureTheory UnitAddTorus Filter
open scoped BigOperators Topology

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private def toCellL2 (f : C(Cell, ℂ)) : CellL2 := f.toLp 2 volume ℂ

private theorem toCellL2_ae (f : C(Cell, ℂ)) :
    ∀ᵐ x ∂(volume : Measure Cell), toCellL2 f x = f x :=
  ContinuousMap.coeFn_toLp _ f

/-- A continuous representative with continuous classical coordinate derivatives
belongs to every real-phase Fourier graph, with its expected shifted gradient. -/
theorem exists_graph_of_classical_derivatives (k : Phase) (f : C(Cell, ℂ))
    (d : Fin 3 → C(Cell, ℂ))
    (hd : ∀ j x t, HasDerivAt (fun s : ℝ => f (x + coordinateShift j s))
      (d j (x + coordinateShift j t)) t) :
    ∃ w : formGraph k, (∀ᵐ x ∂(volume : Measure Cell), formGraphValue k w x = f x) ∧
      ∀ j, ∀ᵐ x ∂(volume : Measure Cell), formGraphGrad k j w x =
        -Complex.I * d j x + (k j : ℂ)*f x := by
  let v := toCellL2 f
  let g (j : Fin 3) : CellL2 := (-Complex.I) • toCellL2 (d j) + (k j : ℂ) • v
  have hc (j : Fin 3) (n : Index) : mFourierCoeff (g j) n = (momentum k n j : ℂ)*mFourierCoeff v n := by
    rw [← coefficientCLM_apply]
    simp only [g, map_add, map_smul, coefficientCLM_apply, smul_eq_mul]
    simp only [v, toCellL2, mFourierCoeff_toLp, mFourierCoeff_coordinateDeriv _ _ _ f.continuous
      (d j).continuous (hd j), momentum, Complex.ofReal_add]
    linear_combination -((2*Real.pi*n j : ℝ) : ℂ) * mFourierCoeff f n * Complex.I_sq
  let w : formGraph k := (formGraphEquiv k).symm ⟨v,g,hc⟩
  refine ⟨w, toCellL2_ae f, fun j => ?_⟩
  change ∀ᵐ x ∂(volume : Measure Cell), g j x = _
  filter_upwards [Lp.coeFn_add ((-Complex.I) • toCellL2 (d j)) ((k j : ℂ) • v),
    Lp.coeFn_smul (-Complex.I) (toCellL2 (d j)), Lp.coeFn_smul (k j : ℂ) v,
    toCellL2_ae (d j), toCellL2_ae f] with x h1 h2 h3 h4 h5
  simp only [g, h1, Pi.add_apply, h2, h3, Pi.smul_apply, smul_eq_mul, v, h4, h5]

/-- The full character test follows from a classical derivative identity for
each pulled-back representative, with all a.e. comparisons made in L². -/
theorem chainOnCharacters_of_classical (q k : Phase) (T : CellL2 →L[ℂ] CellL2)
    (D : Fin 3 → Fin 3 → CellL2 →L[ℂ] CellL2) (f : Index → C(Cell, ℂ))
    (d : Index → Fin 3 → C(Cell, ℂ))
    (hd : ∀ n j x t, HasDerivAt (fun s : ℝ => f n (x + coordinateShift j s))
      (d n j (x + coordinateShift j t)) t)
    (hv : ∀ n, ∀ᵐ x ∂(volume : Measure Cell), T (mFourierBasis n) x = f n x)
    (hg : ∀ n p, ∀ᵐ x ∂(volume : Measure Cell),
      -Complex.I * d n p x + (k p : ℂ)*f n x =
        ∑ i, (momentum q n i : ℂ) * D p i (mFourierBasis n) x) : ChainOnCharacters q k T D := by
  intro n
  obtain ⟨w, hval, hgrad⟩ := exists_graph_of_classical_derivatives k (f n) (d n) (hd n)
  refine ⟨w, Lp.ext ?_, fun p => ?_⟩
  · filter_upwards [hval, hv n] with x h₁ h₂
    exact h₁.trans h₂.symm
  apply Lp.ext
  let g (i : Fin 3) : CellL2 := (momentum q n i : ℂ) • D p i (mFourierBasis n)
  have he (i : Fin 3) : ∀ᵐ x ∂(volume : Measure Cell), g i x =
      (momentum q n i : ℂ) * D p i (mFourierBasis n) x :=
    Lp.coeFn_smul (momentum q n i : ℂ) (D p i (mFourierBasis n))
  filter_upwards [hgrad p, hg n p, Lp.coeFn_finsetSum Finset.univ g, ae_all_iff.mpr he]
    with x h1 h2 h3 h4
  change formGraphGrad k p w x = (∑ i, g i) x
  simp only [h1, h2, h3, Finset.sum_apply, h4]

end PeriodicAcoustic
