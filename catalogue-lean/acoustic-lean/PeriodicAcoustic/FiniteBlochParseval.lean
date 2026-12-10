import PeriodicAcoustic.BlochCellDecomposition
import PeriodicAcoustic.AxialResistanceFibre

/-! Parseval for a finite Bloch sum before extending the transform by density. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem integral_norm_sq_scalarFourierValue (S : Finset Index) (c : Index → ℂ) :
    (∫ k : Cell, ‖scalarFourierValue S c k‖ ^ 2) = ∑ n ∈ S, ‖c n‖ ^ 2 := by
  have h := integral_congr_ae ((AxialResistance.polynomial_ae S c).mono
    fun x hx => congrArg (fun z : ℂ => ‖z‖^2) hx)
  rw [← h, ← mass_fourierCoeff, mass_eq_norm, norm_sq_eq_re_inner (𝕜 := ℂ)]
  have horth : Orthonormal ℂ (mFourierBasis (d := Fin 3)) := mFourierBasis.orthonormal
  change (inner ℂ (∑ n ∈ S, c n • mFourierBasis n) (∑ n ∈ S, c n • mFourierBasis n)).re = _
  rw [horth.inner_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem lintegral_norm_sq_scalarFourierValue (S : Finset Index) (c : Index → ℂ) :
    (∫⁻ k : Cell, ENNReal.ofReal (‖scalarFourierValue S c k‖ ^ 2)) =
      ∑ n ∈ S, ENNReal.ofReal (‖c n‖ ^ 2) := by
  have h : Integrable (fun k : Cell => ‖scalarFourierValue S c k‖ ^ 2) (volume : Measure Cell) :=
    ((scalarFourierValue_continuous S c).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← ofReal_integral_eq_lintegral_ofReal h (Filter.Eventually.of_forall fun _ => sq_nonneg _),
    integral_norm_sq_scalarFourierValue, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]

/-- Finite discrete Fourier transform over the lattice translates meeting
the trial index set. The phase variable is normalized modulo one. -/
def finiteBlochSum (S : Finset Index) (f : Phase → ℂ) (q : Cell) (y : BlochCellPoint) : ℂ :=
  scalarFourierValue S (fun n => f (blochCellAddition (n,y))) q

theorem finiteBlochSum_parseval (S : Finset Index) (f : Phase → ℂ) (hf : Measurable f) :
    (∫⁻ y : BlochCellPoint, (∫⁻ q : Cell, ENNReal.ofReal (‖finiteBlochSum S f q y‖ ^ 2)) ∂blochCellMeasure) =
      ∑ n ∈ S, ∫⁻ y : BlochCellPoint, ENNReal.ofReal (‖f (blochCellAddition (n,y))‖ ^ 2) ∂blochCellMeasure := by
  simp_rw [finiteBlochSum, lintegral_norm_sq_scalarFourierValue]
  rw [lintegral_finsetSum]
  intro n _
  exact ((hf.comp (blochCellAddition_measurable.comp (measurable_const.prodMk measurable_id))).norm.pow_const 2).ennreal_ofReal

end PeriodicAcoustic
