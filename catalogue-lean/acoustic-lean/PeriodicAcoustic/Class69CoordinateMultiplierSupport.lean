import PeriodicAcoustic.Class69TransverseComponentKinetic
import PeriodicAcoustic.Class69WeightedTransverseSpace

/-! A multiplier depending on one coordinate preserves the other
Fourier momentum exactly on each physical test mode. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class69

open Class35 Class37 Class43

attribute [local instance] circleHaarMeasureSpace

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def transverseCoordinatePotential (j : Fin 2) (v : C(UnitAddCircle,ℝ)) : C(TransverseCell,ℝ) :=
  ⟨fun x => v (x j),v.continuous.comp (continuous_apply j)⟩

private theorem integral_fourier_nonzero {m : ℤ} (hm : m ≠ 0) :
    (∫ x : UnitAddCircle, fourier m x) = 0 := by
  change (∫ x, fourier (T := 1) m x ∂AddCircle.haarAddCircle) = 0
  have h := congrFun (fourierCoeff_fourier (T := 1) m) 0
  simpa only [fourierCoeff,neg_zero,fourier_zero,ContinuousMap.one_apply,one_smul,
    Pi.single_eq_of_ne (Ne.symm hm)] using h

theorem transverseCoordinatePotential_coeff_zero (i j : Fin 2) (hij : i ≠ j)
    (v : C(UnitAddCircle,ℝ)) (n : TransverseFrequency) (hn : n i ≠ 0) :
    mFourierCoeff (fun x => (transverseCoordinatePotential j v x:ℂ)) n = 0 := by
  let F (a : Fin 2) (x : UnitAddCircle) := if a = j then fourier (-n a) x*(v x:ℂ) else fourier (-n a) x
  have hInt : mFourierCoeff (fun x => (transverseCoordinatePotential j v x:ℂ)) n =
      ∫ x : TransverseCell, ∏ a : Fin 2, F a (x a) := by
    unfold mFourierCoeff
    apply integral_congr_ae
    filter_upwards with x
    change mFourier (-n) x * (v (x j):ℂ) = _
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hj with rfl | rfl
    · simp [F,mFourier,Fin.prod_univ_two]
      ring
    · simp [F,mFourier,Fin.prod_univ_two,mul_assoc]
  rw [hInt,integral_fintype_prod_volume_eq_prod]
  have hZero : (∫ x : UnitAddCircle, F i x) = 0 := by
    simp only [F,ite_eq_right hij]
    exact integral_fourier_nonzero (neg_ne_zero.mpr hn)
  exact Finset.prod_eq_zero (Finset.mem_univ i) hZero

theorem transverseCoordinatePotential_mode_coeff_zero (i j : Fin 2) (hij : i ≠ j)
    (v : C(UnitAddCircle,ℝ)) (m n : TransverseFrequency) (hn : n i ≠ m i) :
    mFourierCoeff (transversePotential (transverseCoordinatePotential j v)
      (transverseCoordinatePotential j v).continuous (mFourierBasis m)) n = 0 := by
  rw [← mFourierBasis_repr,transversePotential_mode_entry]
  exact transverseCoordinatePotential_coeff_zero i j hij v (n-m) (sub_ne_zero.mpr hn)

theorem transversePartialKinetic_coordinatePotential_mode (i j : Fin 2) (hij : i ≠ j)
    (v : C(UnitAddCircle,ℝ)) (m : TransverseFrequency)
    (hdom : transversePotential (transverseCoordinatePotential j v)
      (transverseCoordinatePotential j v).continuous (mFourierBasis m) ∈ transverseKineticDomain) :
    transversePartialKinetic i ⟨_,hdom⟩ =
      (transversePartialKineticSymbol i m:ℂ) • transversePotential (transverseCoordinatePotential j v)
        (transverseCoordinatePotential j v).continuous (mFourierBasis m) := by
  apply transverseL2_eq_of_fourierCoeff_eq
  intro n
  rw [transversePartialKinetic_coeff]
  change _*mFourierCoeff (transversePotential (transverseCoordinatePotential j v)
    (transverseCoordinatePotential j v).continuous (mFourierBasis m)) n = _
  have hR : mFourierCoeff ((transversePartialKineticSymbol i m:ℂ) •
      transversePotential (transverseCoordinatePotential j v)
        (transverseCoordinatePotential j v).continuous (mFourierBasis m)) n =
      (transversePartialKineticSymbol i m:ℂ)*mFourierCoeff (transversePotential (transverseCoordinatePotential j v)
        (transverseCoordinatePotential j v).continuous (mFourierBasis m)) n := by
    simp only [← mFourierBasis_repr,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  rw [hR]
  by_cases hn : n i = m i
  · rw [show transversePartialKineticSymbol i n = transversePartialKineticSymbol i m from by
      simp only [transversePartialKineticSymbol,transverseMomentum,hn]]
  · rw [transverseCoordinatePotential_mode_coeff_zero i j hij v m n hn,mul_zero,mul_zero]

end PeriodicAcoustic.Class69

