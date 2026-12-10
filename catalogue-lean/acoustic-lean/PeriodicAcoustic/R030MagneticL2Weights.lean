import PeriodicAcoustic.R030MagneticHilbertCoordinates
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! The bounded Pauli connection matrix and positive scalar weight on physical L². -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped ENNReal InnerProductSpace

namespace PeriodicAcoustic.Remark030

open private magneticCellProjection_surjective from PeriodicAcoustic.R030TorusDifferentiation
open private magneticL2_norm_sq from PeriodicAcoustic.R030MagneticHilbertCoordinates

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : (volume : Measure UnitAddCircle).IsAddHaarMeasure :=
  inferInstanceAs AddCircle.haarAddCircle.IsAddHaarMeasure

def magneticScalarToL2 : C(MagneticCell,ℂ) →L[ℂ] ScalarMagneticL2 :=
  ContinuousMap.toLp 2 volume ℂ

theorem magneticScalarToL2_ae (f : C(MagneticCell,ℂ)) :
    ∀ᵐ x ∂(volume : Measure MagneticCell), magneticScalarToL2 f x = f x :=
  ContinuousMap.coeFn_toLp volume f

theorem magneticScalarToL2_injective : Function.Injective magneticScalarToL2 :=
  ContinuousMap.toLp_injective volume

def magneticScalarMultiplier (f : C(MagneticCell,ℂ)) : Remark053.BoundedTorusMultiplier (Fin 2) where
  value := f
  aestronglyMeasurable := f.continuous.aestronglyMeasurable
  bound := ‖f‖
  norm_le := Eventually.of_forall (ContinuousMap.norm_coe_le_norm f)

theorem magneticScalarMultiplier_toL2 (f g : C(MagneticCell,ℂ)) :
    (magneticScalarMultiplier f).mulCLM (magneticScalarToL2 g) = magneticScalarToL2 (f*g) := by
  apply Lp.ext
  have h := (magneticScalarMultiplier f).prodL2_ae (magneticScalarToL2 g)
  filter_upwards [h,magneticScalarToL2_ae g, magneticScalarToL2_ae (f*g)] with x hx hg hm
  change (magneticScalarMultiplier f).prodL2 (magneticScalarToL2 g) x = _
  rw [hx,hg,hm]
  rfl

def magneticSectionL2 (u : MagneticSection)
    (hu : ∀ i, Continuous (fun p => u p i)) (hper : LatticePeriodic u) : MagneticL2 :=
  WithLp.toLp 2 fun i => magneticScalarToL2 (magneticScalarCell (fun p => u p i) (hu i)
    (fun p m n => congrFun (hper p m n) i))

theorem magneticSectionL2_ne_zero (u : MagneticSection)
    (hu : ∀ i, Continuous (fun p => u p i)) (hper : LatticePeriodic u) (hne : u ≠ 0) :
    magneticSectionL2 u hu hper ≠ 0 := by
  intro h
  apply hne
  funext p i
  have hi := congrArg (fun v : MagneticL2 => v i) h
  have hc : magneticScalarCell (fun p => u p i) (hu i)
      (fun p m n => congrFun (hper p m n) i) = 0 := by
    apply magneticScalarToL2_injective
    rw [map_zero]
    exact hi
  have h0 := congrArg (fun f : C(MagneticCell,ℂ) => f (magneticCellProjection p)) hc
  have hproj := magneticScalarCell_projection (fun p => u p i) (hu i)
    (fun p a b => congrFun (hper p a b) i) p
  exact hproj.symm.trans h0

private def magneticConnectionCoefficient (j i l : Fin 2) : C(MagneticCell,ℂ) :=
  magneticScalarCell (fun p => magneticConnection j p i l)
    (magneticConnection_component_smooth j i l).continuous
    (fun p m n => congrFun (congrFun (magneticConnection_latticePeriodic j p m n) i) l)

private theorem magneticConnectionCoefficient_projection (j i l : Fin 2) (p : Position) :
    magneticConnectionCoefficient j i l (magneticCellProjection p) = magneticConnection j p i l :=
  magneticScalarCell_projection _ _ _ p

def magneticMatrixL2 (A : Fin 2 → Fin 2 → C(MagneticCell,ℂ)) : MagneticL2 →L[ℂ] MagneticL2 :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 => ScalarMagneticL2)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i =>
      ∑ l, (magneticScalarMultiplier (A i l)).mulCLM.comp (PiLp.proj 2 _ l))

private theorem magneticMatrixL2_apply (A : Fin 2 → Fin 2 → C(MagneticCell,ℂ))
    (u : MagneticL2) (i : Fin 2) :
    magneticMatrixL2 A u i = ∑ l, (magneticScalarMultiplier (A i l)).mulCLM (u l) := by
  change (∑ l, (magneticScalarMultiplier (A i l)).mulCLM.comp (PiLp.proj 2 _ l)) u = _
  simp

def magneticLowerOrderL2 : MagneticL2 →L[ℂ] MagneticL2 :=
  (-Complex.I) • (magneticMatrixL2 (magneticConnectionCoefficient 0) +
    Complex.I • magneticMatrixL2 (magneticConnectionCoefficient 1))

private theorem squaredTextureNorm_periodic :
    LatticePeriodic (fun p : Position => (textureNormSq p.1 p.2 : ℂ)^2) := by
  intro p m n
  simp [textureNormSq, texture_periodic]

private theorem squaredTextureNorm_continuous :
    Continuous (fun p : Position => (textureNormSq p.1 p.2 : ℂ)^2) := by
  have h : Continuous (fun p : Position => textureNormSq p.1 p.2) := by
    simp_rw [textureNormSq_eq]
    fun_prop
  exact (Complex.continuous_ofReal.comp h).pow 2

def magneticWeightScalar : C(MagneticCell,ℂ) :=
  magneticScalarCell _ squaredTextureNorm_continuous squaredTextureNorm_periodic

private theorem magneticWeightScalar_real_ge_one (x : MagneticCell) :
    (magneticWeightScalar x).im = 0 ∧ 1 ≤ (magneticWeightScalar x).re := by
  obtain ⟨p,rfl⟩ := magneticCellProjection_surjective x
  have h := textureNormSq_one_le p.1 p.2
  unfold magneticWeightScalar
  rw [magneticScalarCell_projection]
  rw [← Complex.ofReal_pow]
  simp only [Complex.ofReal_im, Complex.ofReal_re, true_and]
  nlinarith [sq_nonneg (textureNormSq p.1 p.2 - 1)]

private def magneticScalarWeightL2 : ScalarMagneticL2 →L[ℂ] ScalarMagneticL2 :=
  (magneticScalarMultiplier magneticWeightScalar).mulCLM

def magneticWeightL2 : MagneticL2 →L[ℂ] MagneticL2 :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 => ScalarMagneticL2)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => magneticScalarWeightL2.comp (PiLp.proj 2 _ i))

private theorem magneticScalarWeightL2_positive (u : ScalarMagneticL2) :
    ‖u‖ ^ 2 ≤ (inner ℂ u (magneticScalarWeightL2 u)).re := by
  have h1 : (inner ℂ u u).re = ‖u‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) u).symm
  rw [← h1, L2.inner_def, L2.inner_def]
  change RCLike.re (K := ℂ) (∫ x : MagneticCell, inner ℂ (u x) (u x)) ≤
    RCLike.re (K := ℂ) (∫ x : MagneticCell, inner ℂ (u x) (magneticScalarWeightL2 u x))
  rw [← integral_re (L2.integrable_inner u u), ← integral_re (L2.integrable_inner u (magneticScalarWeightL2 u))]
  apply integral_mono_ae (L2.integrable_inner u u).re (L2.integrable_inner u (magneticScalarWeightL2 u)).re
  filter_upwards [(magneticScalarMultiplier magneticWeightScalar).prodL2_ae u] with x hx
  change (inner ℂ (u x) (u x)).re ≤ (inner ℂ (u x) (magneticScalarWeightL2 u x)).re
  change magneticScalarWeightL2 u x = magneticWeightScalar x * u x at hx
  rw [hx, ← smul_eq_mul, inner_smul_right, Complex.mul_re]
  obtain ⟨him,hre⟩ := magneticWeightScalar_real_ge_one x
  rw [him, zero_mul, sub_zero]
  have h0 : 0 ≤ (inner ℂ (u x) (u x)).re := inner_self_nonneg (𝕜 := ℂ) (x := (u x : ℂ))
  exact le_mul_of_one_le_left h0 hre

private theorem magneticScalarWeightL2_symmetric : magneticScalarWeightL2.toLinearMap.IsSymmetric := by
  intro u v
  change inner ℂ (magneticScalarWeightL2 u) v = inner ℂ u (magneticScalarWeightL2 v)
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(magneticScalarMultiplier magneticWeightScalar).prodL2_ae u,
    (magneticScalarMultiplier magneticWeightScalar).prodL2_ae v] with x hu hv
  change magneticScalarWeightL2 u x = magneticWeightScalar x * u x at hu
  change magneticScalarWeightL2 v x = magneticWeightScalar x * v x at hv
  rw [hu,hv,← smul_eq_mul,← smul_eq_mul,inner_smul_left,inner_smul_right]
  have hr : star (magneticWeightScalar x) = magneticWeightScalar x := by
    apply Complex.ext
    · simp
    · simp [magneticWeightScalar_real_ge_one x |>.1]
  change (starRingEnd ℂ) (magneticWeightScalar x) = magneticWeightScalar x at hr
  rw [hr]

theorem magneticWeightL2_positive (u : MagneticL2) :
    ‖u‖ ^ 2 ≤ (inner ℂ u (magneticWeightL2 u)).re := by
  rw [magneticL2_norm_sq, PiLp.inner_apply, Complex.re_sum]
  exact Finset.sum_le_sum fun i _ => magneticScalarWeightL2_positive (u i)

theorem magneticWeightL2_symmetric : magneticWeightL2.toLinearMap.IsSymmetric := by
  intro u v
  rw [PiLp.inner_apply,PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => magneticScalarWeightL2_symmetric (u i) (v i)

end PeriodicAcoustic.Remark030
