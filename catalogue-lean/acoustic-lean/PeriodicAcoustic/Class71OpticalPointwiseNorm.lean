import PeriodicAcoustic.Class71OpticalFullSliceComm
import PeriodicAcoustic.Class71OpticalFibreParseval
import PeriodicAcoustic.Class71OpticalSliceStationaryMul
import PeriodicAcoustic.Class71OpticalPointwiseCriterion

/-! The two-row optical Fourier operator norm supplies the literal
physical slice inequality for the optimal stationary weight. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped BigOperators ContDiff

namespace PeriodicAcoustic.Class71

open Class37 Class43

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

set_option maxHeartbeats 1300000 in
theorem opticalWeightedCommutatorRows_slice_norm
    (b bbar ρ₀ : C(Cell,ℝ)) (hbar : ∀ x, 0 < bbar x) (hρ : ∀ x, 0 < ρ₀ x)
    (hbarS : AxiallyStationary bbar) (hρS : AxiallyStationary ρ₀)
    (H : Fin 2 → Fin 2 → C(Cell,ℝ)) (H₀ : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hH : ∀ x i j, H i j x = H₀ (transversePoint x) i j)
    (D : HarmonicAxialOpticalSignData b) (c : TransversePhase)
    (hS : ∀ j, Summable (opticalAxialSliceCommEnvelope
      (opticalHorizontalAxialCoefficient D c j) (opticalHorizontalDensityCoefficient D c j)))
    (u : formGraph 0) :
    let B (y : TransverseCell) := bbar (axialCirclePoint 0 y)
    let R (y : TransverseCell) := ρ₀ (axialCirclePoint 0 y)
    let C := opticalPointwiseSliceNorm (opticalHorizontalAxialCoefficient D c)
      (opticalHorizontalDensityCoefficient D c) H₀ hS
    let X := opticalWeightedCommutatorRows bbar ρ₀ hbar hρ H
      (opticalConjugatedSign D.U) (opticalConjugatedSignGraph D.UG) c
    ∀ᵐ y ∂(volume : Measure TransverseCell),
      (∫ t : UnitAddCircle, ∑ i, ‖X u i (axialCirclePoint t y)‖^2) ≤
        ((C y)^2/(B y/R y)) * ∫ t : UnitAddCircle, ‖formGraphValue 0 u (axialCirclePoint t y)‖^2 := by
  intro B R C X
  let J := opticalConjugatedSign D.U
  let JG := opticalConjugatedSignGraph D.UG
  let w := stationaryOpticalWeight bbar ρ₀ hρ
  let s := opticalSqrtProfile w
  have hw (x : Cell) : 0 < w x := stationaryOpticalWeight_pos bbar ρ₀ hbar hρ x
  let r := opticalInvProfile s (fun x => (Real.sqrt_pos.2 (hw x)).ne')
  let A := opticalHorizontalAxialCoefficient D c
  let Q := opticalHorizontalDensityCoefficient D c
  let T := opticalSliceRowsOperator A Q H₀ hS
  have hT (a : C(Cell,ℝ)) (ha : AxiallyStationary a) (t : UnitAddCircle) (y : TransverseCell) :
      a (axialCirclePoint t y) = a (axialCirclePoint 0 y) := by
    obtain ⟨z,rfl⟩ := Quotient.exists_rep t
    have ht : axialCirclePoint (z : UnitAddCircle) y = axialCirclePoint 0 y + coordinateShift 0 z := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [axialCirclePoint,coordinateShift]
    rw [ht]
    exact ha _ _
  have hrS : AxiallyStationary r := by
    have hws := stationaryOpticalWeight_stationary bbar ρ₀ hbarS hρS hρ
    intro x t
    change (Real.sqrt (w (x+coordinateShift 0 t)))⁻¹ = (Real.sqrt (w x))⁻¹
    rw [hws]
  have hHS (i j : Fin 2) : AxiallyStationary (H i j) := by
    intro x t
    have ht : transversePoint (x+coordinateShift 0 t) = transversePoint x := by
      funext k
      simp [transversePoint,coordinateShift]
    rw [hH,hH,ht]
  have hProdS (i j : Fin 2) : AxiallyStationary (r*H i j) := by
    intro x t
    change r (x+coordinateShift 0 t)*H i j (x+coordinateShift 0 t) = r x*H i j x
    rw [hrS,hHS]
  let ry (y : TransverseCell) := r (axialCirclePoint 0 y)
  have hProd (i j : Fin 2) (t : UnitAddCircle) (y : TransverseCell) :
      (r*H i j) (axialCirclePoint t y) = ry y*H₀ y i j := by
    change r (axialCirclePoint t y)*H i j (axialCirclePoint t y) = _
    rw [hT r hrS,hH]
    rfl
  have hRy (y : TransverseCell) : (ry y)^2 = 1/(B y/R y) := by
    change (Real.sqrt (B y/R y))⁻¹^2 = _
    rw [inv_pow,Real.sq_sqrt (div_nonneg (hbar _).le (hρ _).le),one_div]
  obtain ⟨v,rfl⟩ := D.UG.surjective u
  let V := formGraphValue 0
  let v₀ := V v
  let L (j : Fin 2) := opticalAxialFirstOrderCommCLM (A j) (Q j) v
  let Y (i : Fin 2) := ∑ j : Fin 2, realProfileMul (r*H i j) (L j)
  have hX (i : Fin 2) : X (D.UG v) i = D.U (Y i) := by
    change (∑ j : Fin 2, realProfileMul (r*H i j) (opticalHorizontalCommutator J JG c 0 (D.UG v) j)) = _
    rw [show D.U (Y i) = ∑ j : Fin 2, D.U (realProfileMul (r*H i j) (L j)) by
      exact map_sum D.U (fun j => realProfileMul (r*H i j) (L j)) Finset.univ]
    apply Finset.sum_congr rfl
    intro j _
    rw [harmonicOptical_horizontalComm_pullback, D.pullback_commutes_stationary _ (hProdS i j)]
    rfl
  have hMass (i : Fin 2) : ∀ᵐ y ∂(volume : Measure TransverseCell),
      opticalFibreMass (X (D.UG v) i) y = ‖opticalSliceCoefficients (Y i) y‖^2 := by
    rw [hX]
    exact (D.pullback_fibreMass (Y i)).trans (opticalFibreMass_eq_sliceCoefficients_ae (Y i))
  have hInput : ∀ᵐ y ∂(volume : Measure TransverseCell),
      opticalFibreMass (V (D.UG v)) y = ‖opticalSliceCoefficients v₀ y‖^2 := by
    rw [opticalHalfDensityGraphEquiv_matches_value D.P D.g D.hg D.U D.UG D.hU D.hUG v]
    exact (D.pullback_fibreMass v₀).trans (opticalFibreMass_eq_sliceCoefficients_ae v₀)
  have hQ (i : Fin 2) : ∀ᵐ y ∂(volume : Measure TransverseCell),
      opticalSliceCoefficients (Y i) y = (ry y : ℂ) • T y (opticalSliceCoefficients v₀ y) i := by
    filter_upwards [opticalSliceCoefficients_finsetSum_ae Finset.univ (fun j => realProfileMul (r*H i j) (L j)),
      ae_all_iff.mpr (fun j => opticalSliceCoefficients_mul_stationary_ae (r*H i j)
        (hProdS i j) (fun y => ry y*H₀ y i j) (hProd i j) (L j)),
      ae_all_iff.mpr (fun j => opticalSliceFirstOrderComm_coefficients_ae (A j) (Q j) (hS j) v)]
      with y h1 h2 h3
    change opticalSliceCoefficients (∑ j : Fin 2, realProfileMul (r*H i j) (L j)) y = _
    rw [h1,opticalSliceRowsOperator_apply,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [h2 j]
    change ((ry y*H₀ y i j : ℝ) : ℂ) •
        opticalSliceCoefficients (opticalAxialFirstOrderCommCLM (A j) (Q j) v) y = _
    rw [h3 j,Complex.ofReal_mul,smul_smul]
  filter_upwards [ae_all_iff.mpr hMass,ae_all_iff.mpr hQ,hInput,
    ae_all_iff.mpr (fun i => opticalFibreMass_ae_slice_integrable (X (D.UG v) i))]
    with y h1 h2 h3 h4
  rw [integral_finsetSum Finset.univ (fun i _ => h4 i)]
  change (∑ i, opticalFibreMass (X (D.UG v) i) y) ≤
    (C y)^2/(B y/R y)*opticalFibreMass (V (D.UG v)) y
  simp_rw [h1,h2,h3,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,← Finset.mul_sum]
  rw [hRy]
  calc
    _ ≤ (1/(B y/R y))*((C y)^2*‖opticalSliceCoefficients v₀ y‖^2) :=
      mul_le_mul_of_nonneg_left (opticalSliceRowsOperator_sq_le A Q H₀ hS y _)
        (div_nonneg zero_le_one (div_nonneg (hbar _).le (hρ _).le))
    _ = _ := by ring

end PeriodicAcoustic.Class71

