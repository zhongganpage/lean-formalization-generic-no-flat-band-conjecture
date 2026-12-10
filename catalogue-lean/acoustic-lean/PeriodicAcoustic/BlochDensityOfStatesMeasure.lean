import PeriodicAcoustic.BlochDensityOfStates
import PeriodicAcoustic.ResolventSpectralShift
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! The per-cell Borel density-of-states measure, formed from the phase
averaged scalar spectral measures of a full cell Fourier basis. -/

noncomputable section

open Filter Set MeasureTheory UnitAddTorus
open scoped ENNReal InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
  (hs : ∀ x i j, A x i j = A x j i)

/-- The inverse Bloch image of the phase-constant section with value the
`n`th cell Fourier basis vector. -/
def cellFourierLaunch (n : Index) : WholeSpaceL2 :=
  periodicWholeSpaceBlochEquiv.symm (Lp.const 2 (volume : Measure Cell) (mFourierBasis n))

theorem cellFourierLaunch_bloch_ae (n : Index) :
    (fun q : Cell => periodicWholeSpaceBlochEquiv (cellFourierLaunch n) q) =ᵐ[volume]
      fun _ => mFourierBasis n := by
  simp only [cellFourierLaunch, LinearIsometryEquiv.apply_symm_apply]
  exact Lp.coeFn_const 2 volume (mFourierBasis n)

private theorem physicalReference_preimage_singleton (E : ℝ) :
    (fun r : ℝ => r⁻¹ - 1) ⁻¹' {E} = {(1 + E)⁻¹} := by
  ext r
  change (r⁻¹ - 1 = E) ↔ r = (1 + E)⁻¹
  constructor
  · intro hr
    have h := congrArg (fun x : ℝ => (x + 1)⁻¹) hr
    simpa only [sub_add_cancel, inv_inv, add_comm E 1] using h
  · rintro rfl
    rw [inv_inv]
    ring

theorem physicalEnergySpectralMeasure_singleton_eq_reference (v : WholeSpaceL2) (E : ℝ) :
    physicalEnergySpectralMeasure A hA a ha hell hs v {E} =
      wholeResolventVectorMeasure A hA a ha hell hs v {(1 + E)⁻¹} := by
  have hf : Measurable (fun r : ℝ => r⁻¹ - 1) := measurable_inv.comp measurable_id |>.sub_const 1
  rw [physicalEnergySpectralMeasure, Measure.map_apply hf (measurableSet_singleton E),
    physicalReference_preimage_singleton]

theorem fibreEigenTest_ker_eq_spectralShift (E : ℝ) (k : Phase) :
    (fibreEigenTest A hA a ha hell E k).ker =
      (spectralShift (fibreResolvent A hA a ha hell k) (1 + E)⁻¹).ker := by
  by_cases hE : 1 + (E : ℂ) = 0
  · have hr : 1 + E = 0 := by simpa using congrArg Complex.re hE
    ext x
    change fibreEigenTest A hA a ha hell E k x = 0 ↔
      spectralShift (fibreResolvent A hA a ha hell k) (1 + E)⁻¹ x = 0
    simp [fibreEigenTest, hE, hr, spectralShift_apply]
    exact ⟨fun h => h ▸ (fibreResolvent A hA a ha hell k).map_zero, fun h =>
      fibreResolvent_injective A hA a ha hell k (h.trans (fibreResolvent A hA a ha hell k).map_zero.symm)⟩
  · rw [fibreEigenTest_ker_eq_eigenspace A hA a ha hell E k hE]
    ext x
    rw [Module.End.mem_eigenspace_iff]
    change fibreResolvent A hA a ha hell k x = (1 + (E : ℂ))⁻¹ • x ↔
      spectralShift (fibreResolvent A hA a ha hell k) (1 + E)⁻¹ x = 0
    rw [spectralShift_apply, sub_eq_zero]
    norm_cast

theorem fibreEnergyProjection_eq_shift (E : ℝ) (k : Phase) :
    fibreEnergyProjection A hA a ha hell E k =
      kernelProjection (spectralShift (fibreResolvent A hA a ha hell k) (1 + E)⁻¹) := by
  let F (K : {S : Submodule ℂ CellL2 // IsClosed (S : Set CellL2)}) : CellL2 →L[ℂ] CellL2 :=
    letI : CompleteSpace K.val := K.property.completeSpace_coe
    K.val.starProjection
  let T := fibreEigenTest A hA a ha hell E k
  let U := spectralShift (fibreResolvent A hA a ha hell k) (1 + E)⁻¹
  change F ⟨T.ker,T.isClosed_ker⟩ = F ⟨U.ker,U.isClosed_ker⟩
  exact congrArg F (Subtype.ext (fibreEigenTest_ker_eq_spectralShift A hA a ha hell E k))

private theorem fibreResolventVectorMeasure_cellFourierLaunch_singleton_real (n : Index) (E : ℝ) :
    (fun q : Cell => (fibreResolventVectorMeasure A hA a ha hell hs (cellFourierLaunch n) q).real
      {(1 + E)⁻¹}) =ᵐ[volume]
      fun q : Cell => ‖fibreEnergyProjection A hA a ha hell E (blochPhaseLift q) (mFourierBasis n)‖^2 := by
  filter_upwards [cellFourierLaunch_bloch_ae n] with q hq
  change periodicWholeSpaceBlochEquiv (cellFourierLaunch n) q = mFourierBasis n at hq
  rw [fibreResolventVectorMeasure, hq, scalarSpectralMeasure_singleton_real,
    fibreEnergyProjection_eq_shift A hA a ha hell E (blochPhaseLift q)]

/-- The physical singleton mass from an individual cell Fourier vector is its
normalized phase average of the fibre projection diagonal. -/
theorem physicalEnergySpectralMeasure_cellFourierLaunch_singleton (n : Index) (E : ℝ) :
    physicalEnergySpectralMeasure A hA a ha hell hs (cellFourierLaunch n) {E} =
      ∫⁻ q : Cell, ENNReal.ofReal
        (‖fibreEnergyProjection A hA a ha hell E (blochPhaseLift q) (mFourierBasis n)‖^2) := by
  have : IsFiniteMeasure (wholeResolventVectorMeasure A hA a ha hell hs (cellFourierLaunch n)) := by
    unfold wholeResolventVectorMeasure
    infer_instance
  rw [physicalEnergySpectralMeasure_singleton_eq_reference A hA a ha hell hs,
    ← ofReal_measureReal (measure_ne_top _ _), wholeResolventVectorMeasure_closed_transfer
      A hA a ha hell hs _ (isClosed_singleton (x := (1 + E)⁻¹)),
    integral_congr_ae (fibreResolventVectorMeasure_cellFourierLaunch_singleton_real A hA a ha hell hs n E)]
  apply ofReal_integral_eq_lintegral_ofReal
  · have hm := fibreEnergyProjection_aestronglyMeasurable A hA a ha hell E (mFourierBasis n)
    refine (integrable_const (‖mFourierBasis n‖^2)).mono' (hm.norm.pow 2) ?_
    exact Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_kernelProjection_apply_le _ _) 2
  · exact Eventually.of_forall fun _ => sq_nonneg _

/-- The per-cell density-of-states measure in physical energy coordinates.
Each scalar summand represents one diagonal entry in the cell Fourier basis. -/
def blochDensityOfStatesMeasure : Measure ℝ :=
  Measure.sum (fun n : Index => physicalEnergySpectralMeasure A hA a ha hell hs (cellFourierLaunch n))

theorem blochDensityOfStatesMeasure_singleton (E : ℝ) :
    blochDensityOfStatesMeasure A hA a ha hell hs {E} = blochDOSAtom A hA a ha hell E := by
  rw [blochDensityOfStatesMeasure, Measure.sum_apply _ (measurableSet_singleton E),
    blochDOSAtom_eq_sum_basis_integrals]
  simp only [physicalEnergySpectralMeasure_cellFourierLaunch_singleton]

/-- A positive atom of the per-cell Borel DOS measure is equivalent to a
flat band at the same physical energy. -/
theorem blochDensityOfStatesMeasure_pos_singleton_iff_flat (E : ℝ) :
    0 < blochDensityOfStatesMeasure A hA a ha hell hs {E} ↔ Flat A E := by
  rw [blochDensityOfStatesMeasure_singleton, blochDOSAtom_pos_iff_flat]

theorem blochDensityOfStatesMeasure_singleton_ge_one_iff_flat (E : ℝ) :
    1 ≤ blochDensityOfStatesMeasure A hA a ha hell hs {E} ↔ Flat A E := by
  rw [blochDensityOfStatesMeasure_singleton, one_le_blochDOSAtom_iff_flat]

/-- Every null Borel set that contains no flat energy has zero DOS measure. -/
theorem blochDensityOfStatesMeasure_null_off_flat {N : Set ℝ} (hN : MeasurableSet N)
    (hn : volume N = 0) (hflat : ∀ E ∈ N, ¬ Flat A E) :
    blochDensityOfStatesMeasure A hA a ha hell hs N = 0 := by
  rw [blochDensityOfStatesMeasure, Measure.sum_apply _ hN]
  exact ENNReal.tsum_eq_zero.mpr fun _ =>
    physicalEnergySpectralMeasure_null_off_flat A hA a ha hell hs _ hN hn hflat

end PeriodicAcoustic
