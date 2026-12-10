import PeriodicAcoustic.R030MagneticFibre
import PeriodicAcoustic.R030FourierChiralAdjoint

/-! The adjoint of the closed magnetic plus graph is the literal
minus Bloch differential factor at real phases. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped Matrix InnerProductSpace

namespace PeriodicAcoustic.Remark030

open private magneticCellProjection_surjective from PeriodicAcoustic.R030TorusDifferentiation
open private magneticConnectionCoefficient magneticConnectionCoefficient_projection magneticMatrixL2_apply
  from PeriodicAcoustic.R030MagneticL2Weights
open private magneticComponentCell magneticComponentCell_projection magneticScalarToL2_fourier
  magneticConjugate magneticConjugate_apply from PeriodicAcoustic.R030MagneticFibre

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem magneticConnectionCoefficient_skew (j i l : Fin 2) (x : MagneticCell) :
    star (magneticConnectionCoefficient j l i x) = -magneticConnectionCoefficient j i l x := by
  obtain ⟨p,rfl⟩ := magneticCellProjection_surjective x
  rw [magneticConnectionCoefficient_projection, magneticConnectionCoefficient_projection]
  exact congrFun (congrFun (magneticConnection_skewHermitian j p) i) l

private theorem magneticScalarMultiplier_adjoint_pair (a b : C(MagneticCell,ℂ))
    (hab : ∀ x, star (a x) = -b x) (u v : ScalarMagneticL2) :
    inner ℂ ((magneticScalarMultiplier a).mulCLM u) v =
      -inner ℂ u ((magneticScalarMultiplier b).mulCLM v) := by
  rw [L2.inner_def,L2.inner_def, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [(magneticScalarMultiplier a).prodL2_ae u, (magneticScalarMultiplier b).prodL2_ae v]
    with x hx hy
  change inner ℂ ((magneticScalarMultiplier a).prodL2 u x) (v x) =
    -inner ℂ (u x) ((magneticScalarMultiplier b).prodL2 v x)
  rw [hx,hy,← smul_eq_mul,← smul_eq_mul,inner_smul_left,inner_smul_right]
  have hh : (starRingEnd ℂ) (a x) = -b x := hab x
  change (starRingEnd ℂ) (a x) * inner ℂ (u x) (v x) =
    -(b x * inner ℂ (u x) (v x))
  rw [hh,neg_mul]

private theorem magneticConnectionL2_adjoint (j : Fin 2) :
    (magneticMatrixL2 (magneticConnectionCoefficient j)).adjoint =
      -magneticMatrixL2 (magneticConnectionCoefficient j) := by
  let A := magneticMatrixL2 (magneticConnectionCoefficient j)
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℂ
  intro v
  change inner ℂ (A.adjoint u) v = inner ℂ (-A u) v
  rw [ContinuousLinearMap.adjoint_inner_left, inner_neg_left, ← neg_inj, neg_neg]
  change -inner ℂ u (A v) = inner ℂ (A u) v
  symm
  rw [PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_neg_distrib]
  simp only [A, magneticMatrixL2_apply, sum_inner, inner_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
    magneticScalarMultiplier_adjoint_pair _ _ (magneticConnectionCoefficient_skew j l i) (u l) (v i)

private def signedMagneticLowerOrderL2 (sign : ℂ) : MagneticL2 →L[ℂ] MagneticL2 :=
  (-Complex.I) • (magneticMatrixL2 (magneticConnectionCoefficient 0) +
    (sign * Complex.I) • magneticMatrixL2 (magneticConnectionCoefficient 1))

private theorem signedMagneticLowerOrderL2_plus :
    signedMagneticLowerOrderL2 1 = magneticLowerOrderL2 := by
  simp [signedMagneticLowerOrderL2, magneticLowerOrderL2]

private theorem signedMagneticLowerOrderL2_minus :
    signedMagneticLowerOrderL2 (-1) = magneticLowerOrderL2.adjoint := by
  simp only [signedMagneticLowerOrderL2, magneticLowerOrderL2,
    map_smulₛₗ, map_add,
    magneticConnectionL2_adjoint, map_neg, Complex.conj_I]
  module

private theorem magneticConjugate_adjoint (A : MagneticL2 →L[ℂ] MagneticL2) :
    (magneticConjugate A).adjoint = magneticConjugate A.adjoint := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  obtain ⟨u,rfl⟩ := magneticFourierEquiv.surjective x
  obtain ⟨v,rfl⟩ := magneticFourierEquiv.surjective y
  rw [ContinuousLinearMap.adjoint_inner_left, magneticConjugate_apply, magneticConjugate_apply,
    magneticFourierEquiv.inner_map_map, magneticFourierEquiv.inner_map_map,
    ContinuousLinearMap.adjoint_inner_left]

private def signedChiralFourierSymbol (sign : ℂ) (k : Fin 2 → ℝ) (a : MagneticFourierIndex) : ℂ :=
  (2 * Real.pi * (a.1 0 : ℝ) + k 0 : ℝ) +
    (sign * Complex.I) * (2 * Real.pi * (a.1 1 : ℝ) + k 1 : ℝ)

def magneticSignedFibreFactor (sign : ℂ) (k : Fin 2 → ℝ) :
    MagneticFourierL2 →ₗ.[ℂ] MagneticFourierL2 :=
  fourierFactor (signedChiralFourierSymbol sign k) (magneticConjugate (signedMagneticLowerOrderL2 sign))

theorem magneticSignedFibreFactor_plus (k : Fin 2 → ℝ) :
    magneticSignedFibreFactor 1 k = magneticFibreFactor k := by
  unfold magneticSignedFibreFactor magneticFibreFactor
  rw [signedMagneticLowerOrderL2_plus]
  congr 1
  funext a
  simp [signedChiralFourierSymbol,chiralFourierSymbol]

theorem magneticSignedFibreFactor_minus (k : Fin 2 → ℝ) :
    magneticSignedFibreFactor (-1) k = (magneticFibreFactor k).adjoint := by
  unfold magneticFibreFactor magneticSignedFibreFactor
  rw [fourierFactor_adjoint, magneticConjugate_adjoint, signedMagneticLowerOrderL2_minus]
  congr 1
  funext a
  simp [signedChiralFourierSymbol,chiralFourierSymbol,Complex.conj_I]

private def signedMagneticLowerOrderCell (sign : ℂ) (u : Fin 2 → C(MagneticCell,ℂ)) (i : Fin 2) : C(MagneticCell,ℂ) :=
  (-Complex.I) • ((∑ l, magneticConnectionCoefficient 0 i l * u l) +
    (sign * Complex.I) • (∑ l, magneticConnectionCoefficient 1 i l * u l))

private theorem signedMagneticLowerOrderL2_smooth (sign : ℂ) (u : MagneticSection)
    (hu : ∀ i, Continuous (fun p => u p i)) (hper : LatticePeriodic u) (i : Fin 2) :
    signedMagneticLowerOrderL2 sign (magneticSectionL2 u hu hper) i =
      magneticScalarToL2 (signedMagneticLowerOrderCell sign (magneticComponentCell u hu hper) i) := by
  have h (j l : Fin 2) :
      (magneticScalarMultiplier (magneticConnectionCoefficient j i l)).mulCLM
        (magneticSectionL2 u hu hper l) =
        magneticScalarToL2 (magneticConnectionCoefficient j i l * magneticComponentCell u hu hper l) :=
    magneticScalarMultiplier_toL2 _ _
  simp only [signedMagneticLowerOrderCell, signedMagneticLowerOrderL2, smul_apply, add_apply,
    PiLp.smul_apply, PiLp.add_apply, magneticMatrixL2_apply, map_smul, map_add, map_sum, h]

theorem magneticSignedFibreFactor_smooth_graph (sign : ℂ) (k : Fin 2 → ℝ) (u : MagneticSection)
    (hu : ∀ i, ContDiff ℝ ⊤ (fun p => u p i)) (hper : LatticePeriodic u) :
    let F := magneticBlochFactor sign (fun j => (k j : ℂ)) u
    let U := magneticSectionL2 u (fun i => (hu i).continuous) hper
    let W := magneticSectionL2 F
      (fun i => (magneticBlochFactor_component_smooth sign (fun j => (k j : ℂ)) hu i).continuous)
      (magneticBlochFactor_latticePeriodic sign (fun j => (k j : ℂ)) hper)
    (magneticFourierEquiv U, magneticFourierEquiv W) ∈ (magneticSignedFibreFactor sign k).graph := by
  intro F U W
  let Uc := magneticComponentCell u (fun i => (hu i).continuous) hper
  let Dc (j i : Fin 2) := magneticScalarCell (coordinateDerivative j (fun p => u p i))
    (coordinateDerivative_smooth j (hu i)).continuous
    (coordinateDerivative_latticePeriodic j (fun p a b => congrFun (hper p a b) i))
  let Fc := magneticComponentCell F
      (fun i => (magneticBlochFactor_component_smooth sign (fun j => (k j : ℂ)) hu i).continuous)
      (magneticBlochFactor_latticePeriodic sign (fun j => (k j : ℂ)) hper)
  have hF (i : Fin 2) : Fc i =
      (-Complex.I) • (Dc 0 i + (sign * Complex.I) • Dc 1 i) +
        ((k 0 : ℂ) + (sign * Complex.I) * (k 1 : ℂ)) • Uc i + signedMagneticLowerOrderCell sign Uc i := by
    ext x
    obtain ⟨p,rfl⟩ := magneticCellProjection_surjective x
    simp only [Fc, magneticComponentCell_projection, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      Dc, magneticScalarCell_projection, Uc, signedMagneticLowerOrderCell, ContinuousMap.coe_sum,
      ContinuousMap.mul_apply, magneticConnectionCoefficient_projection, Finset.sum_apply,
      smul_eq_mul, F, magneticBlochFactor, covariantCoordinate, Pi.add_apply,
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
  simp only [magneticFourierEquiv_apply, magneticConjugate_apply, signedChiralFourierSymbol]
  change mFourierCoeff (magneticScalarToL2 (Fc i)) n =
      _ * mFourierCoeff (magneticScalarToL2 (Uc i)) n + mFourierCoeff (signedMagneticLowerOrderL2 sign U i) n
  rw [hF, signedMagneticLowerOrderL2_smooth]
  simp only [map_add, map_smul, Remark053.torusFourier_add, Remark053.torusFourier_smul, hD]
  ring_nf
  simp [Complex.I_sq]
  ring

end PeriodicAcoustic.Remark030
