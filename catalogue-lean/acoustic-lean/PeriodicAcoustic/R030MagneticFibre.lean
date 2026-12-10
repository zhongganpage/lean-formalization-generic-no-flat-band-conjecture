import PeriodicAcoustic.R030GenusOneBridge
import PeriodicAcoustic.R030MagneticL2Weights

/-! The physical smooth Bloch factor inside its closed two-channel L² graph. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Remark030

open private magneticCellProjection_surjective from PeriodicAcoustic.R030TorusDifferentiation
open private magneticConnectionCoefficient magneticConnectionCoefficient_projection magneticMatrixL2_apply
  from PeriodicAcoustic.R030MagneticL2Weights

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private def magneticConjugate (A : MagneticL2 →L[ℂ] MagneticL2) :
    MagneticFourierL2 →L[ℂ] MagneticFourierL2 :=
  magneticFourierEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (A.comp magneticFourierEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap)

private theorem magneticConjugate_apply (A : MagneticL2 →L[ℂ] MagneticL2) (u : MagneticL2) :
    magneticConjugate A (magneticFourierEquiv u) = magneticFourierEquiv (A u) := by
  change magneticFourierEquiv (A (magneticFourierEquiv.symm (magneticFourierEquiv u))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

def magneticFibreFactor (k : Fin 2 → ℝ) : MagneticFourierL2 →ₗ.[ℂ] MagneticFourierL2 :=
  fourierFactor (chiralFourierSymbol k) (magneticConjugate magneticLowerOrderL2)

def magneticFibreWeight : MagneticFourierL2 →L[ℂ] MagneticFourierL2 :=
  magneticConjugate magneticWeightL2

theorem magneticFibreWeight_positive (u : MagneticFourierL2) :
    ‖u‖ ^ 2 ≤ (inner ℂ u (magneticFibreWeight u)).re := by
  obtain ⟨v,rfl⟩ := magneticFourierEquiv.surjective u
  rw [magneticFibreWeight, magneticConjugate_apply, magneticFourierEquiv.inner_map_map,
    magneticFourierEquiv.norm_map]
  exact magneticWeightL2_positive v

theorem magneticFibreWeight_symmetric : magneticFibreWeight.toLinearMap.IsSymmetric := by
  intro x y
  obtain ⟨u,rfl⟩ := magneticFourierEquiv.surjective x
  obtain ⟨v,rfl⟩ := magneticFourierEquiv.surjective y
  change inner ℂ (magneticFibreWeight (magneticFourierEquiv u)) (magneticFourierEquiv v) =
    inner ℂ (magneticFourierEquiv u) (magneticFibreWeight (magneticFourierEquiv v))
  rw [magneticFibreWeight, magneticConjugate_apply, magneticConjugate_apply,
    magneticFourierEquiv.inner_map_map, magneticFourierEquiv.inner_map_map]
  exact magneticWeightL2_symmetric u v

private theorem magneticScalarToL2_fourier (f : C(MagneticCell,ℂ)) (n : Fin 2 → ℤ) :
    mFourierCoeff (magneticScalarToL2 f) n = mFourierCoeff f n := by
  unfold mFourierCoeff
  apply integral_congr_ae
  filter_upwards [magneticScalarToL2_ae f] with x hx
  rw [hx]

private def magneticComponentCell (u : MagneticSection)
    (hu : ∀ i, Continuous (fun p => u p i)) (hper : LatticePeriodic u) (i : Fin 2) : C(MagneticCell,ℂ) :=
  magneticScalarCell (fun p => u p i) (hu i) (fun p a b => congrFun (hper p a b) i)

private theorem magneticComponentCell_projection (u : MagneticSection)
    (hu : ∀ i, Continuous (fun p => u p i)) (hper : LatticePeriodic u) (i : Fin 2) (p : Position) :
    magneticComponentCell u hu hper i (magneticCellProjection p) = u p i :=
  magneticScalarCell_projection _ _ _ p

private def magneticLowerOrderCell (u : Fin 2 → C(MagneticCell,ℂ)) (i : Fin 2) : C(MagneticCell,ℂ) :=
  (-Complex.I) • ((∑ l, magneticConnectionCoefficient 0 i l * u l) +
    Complex.I • (∑ l, magneticConnectionCoefficient 1 i l * u l))

private theorem magneticLowerOrderL2_smooth (u : MagneticSection)
    (hu : ∀ i, Continuous (fun p => u p i)) (hper : LatticePeriodic u) (i : Fin 2) :
    magneticLowerOrderL2 (magneticSectionL2 u hu hper) i =
      magneticScalarToL2 (magneticLowerOrderCell (magneticComponentCell u hu hper) i) := by
  have h (j l : Fin 2) :
      (magneticScalarMultiplier (magneticConnectionCoefficient j i l)).mulCLM
        (magneticSectionL2 u hu hper l) =
        magneticScalarToL2 (magneticConnectionCoefficient j i l * magneticComponentCell u hu hper l) :=
    magneticScalarMultiplier_toL2 _ _
  simp only [magneticLowerOrderCell, magneticLowerOrderL2, smul_apply, add_apply,
    PiLp.smul_apply, PiLp.add_apply, magneticMatrixL2_apply, map_smul, map_add, map_sum, h]

theorem magneticFibreFactor_smooth_graph (k : Fin 2 → ℝ) (u : MagneticSection)
    (hu : ∀ i, ContDiff ℝ ⊤ (fun p => u p i)) (hper : LatticePeriodic u) :
    let F := magneticBlochFactor 1 (fun j => (k j : ℂ)) u
    let U := magneticSectionL2 u (fun i => (hu i).continuous) hper
    let W := magneticSectionL2 F
      (fun i => (magneticBlochFactor_component_smooth 1 (fun j => (k j : ℂ)) hu i).continuous)
      (magneticBlochFactor_latticePeriodic 1 (fun j => (k j : ℂ)) hper)
    (magneticFourierEquiv U, magneticFourierEquiv W) ∈ (magneticFibreFactor k).graph := by
  intro F U W
  let Uc := magneticComponentCell u (fun i => (hu i).continuous) hper
  let Dc (j i : Fin 2) := magneticScalarCell (coordinateDerivative j (fun p => u p i))
    (coordinateDerivative_smooth j (hu i)).continuous
    (coordinateDerivative_latticePeriodic j (fun p a b => congrFun (hper p a b) i))
  let Fc := magneticComponentCell F
      (fun i => (magneticBlochFactor_component_smooth 1 (fun j => (k j : ℂ)) hu i).continuous)
      (magneticBlochFactor_latticePeriodic 1 (fun j => (k j : ℂ)) hper)
  have hF (i : Fin 2) : Fc i =
      (-Complex.I) • (Dc 0 i + Complex.I • Dc 1 i) +
        ((k 0 : ℂ) + Complex.I * (k 1 : ℂ)) • Uc i + magneticLowerOrderCell Uc i := by
    ext x
    obtain ⟨p,rfl⟩ := magneticCellProjection_surjective x
    simp only [Fc, magneticComponentCell_projection, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      Dc, magneticScalarCell_projection, Uc, magneticLowerOrderCell, ContinuousMap.coe_sum,
      ContinuousMap.mul_apply, magneticConnectionCoefficient_projection, Finset.sum_apply,
      smul_eq_mul, F, magneticBlochFactor, covariantCoordinate, one_mul, Pi.add_apply,
      Pi.smul_apply, Matrix.mulVec, dotProduct, magneticSectionPartial]
    ring
  have hD (j i : Fin 2) (n : Fin 2 → ℤ) :
      mFourierCoeff (magneticScalarToL2 (Dc j i)) n =
        (((2 * Real.pi * n j : ℝ) : ℂ) * Complex.I) *
          mFourierCoeff (magneticScalarToL2 (Uc i)) n := by
    rw [magneticScalarToL2_fourier, magneticScalarToL2_fourier]
    exact magneticScalarCell_fourier_derivative (fun p => u p i) (hu i)
      (fun p a b => congrFun (hper p a b) i) j n
  apply (fourierFactor_mem_graph_iff _ _ _ _).mpr
  rintro ⟨n,i⟩
  simp only [magneticFourierEquiv_apply, magneticConjugate_apply, chiralFourierSymbol]
  change mFourierCoeff (magneticScalarToL2 (Fc i)) n =
      _ * mFourierCoeff (magneticScalarToL2 (Uc i)) n + mFourierCoeff (magneticLowerOrderL2 U i) n
  rw [hF, magneticLowerOrderL2_smooth]
  simp only [map_add, map_smul, Remark053.torusFourier_add, Remark053.torusFourier_smul, hD]
  ring_nf
  simp [Complex.I_sq]
  ring

theorem magneticFibreFactor_smooth_null (k : Fin 2 → ℝ) (u : MagneticSection)
    (hu : ∀ i, ContDiff ℝ ⊤ (fun p => u p i)) (hper : LatticePeriodic u)
    (hne : u ≠ 0) (hzero : magneticBlochFactor 1 (fun j => (k j : ℂ)) u = 0) :
    ∃ z : MagneticFourierL2, z ≠ 0 ∧ (z,0) ∈ (magneticFibreFactor k).graph := by
  let U := magneticSectionL2 u (fun i => (hu i).continuous) hper
  refine ⟨magneticFourierEquiv U, ?_, ?_⟩
  · exact fun h => magneticSectionL2_ne_zero u _ hper hne
      (magneticFourierEquiv.injective (h.trans magneticFourierEquiv.map_zero.symm))
  · have h := magneticFibreFactor_smooth_graph k u hu hper
    dsimp only at h
    suffices hW : ∀ (u : MagneticSection) (hc : ∀ i, Continuous (fun p => u p i))
        (hp : LatticePeriodic u), u = 0 → magneticSectionL2 u hc hp = 0 by
      rwa [hW _ _ _ hzero, map_zero] at h
    rintro _ hc hp rfl
    ext i : 1
    change magneticScalarToL2 _ = 0
    rw [← magneticScalarToL2.map_zero]
    congr 1

end PeriodicAcoustic.Remark030
