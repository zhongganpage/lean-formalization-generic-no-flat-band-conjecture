import PeriodicAcoustic.Class67SeparatedGraph
import PeriodicAcoustic.Class36SliceEnvelope

/-! The literal slice half-tests give the global physical axial gap.
A slice-dependent axial translation conjugates each finite test by
unit Fourier factors. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class67

open Class35 Class37 Class43 Class60

attribute [local instance] circleHaarMeasureSpace

def sliceHalfPairing (b : Cell → ℝ) (y : TransverseCell) (a s : ℝ) (J : Finset ℤ)
    (z : ℤ → ℂ) : ℝ :=
  let I := J.filter fun n => axialMomentumSign a n = s
  ∑ n ∈ I, ∑ m ∈ I, s * (Class60.axialMomentum a n + Class60.axialMomentum a m) *
    (axialSliceFourierCoeff b y (n - m) * (conj (z n) * z m)).re

/-- The two sign compressions of the first-order expression on each
individual transverse slice. -/
def PointwiseAxialHalfGap (b : Cell → ℝ) (a δ : ℝ) : Prop :=
  ∀ (y : TransverseCell) (J : Finset ℤ) (z : ℤ → ℂ) (s : ℝ), s = 1 ∨ s = -1 →
    δ * ∑ n ∈ J.filter (fun n => axialMomentumSign a n = s), |Class60.axialMomentum a n| * ‖z n‖^2 ≤
      sliceHalfPairing b y a s J z

theorem PointwiseAxialHalfGap.transported (b : Cell → ℝ) (a δ : ℝ) {ψ : Cell → ℝ}
    (hψ : TransverseFunction ψ) (hGap : PointwiseAxialHalfGap b a δ) :
    PointwiseAxialHalfGap (transportedAxialProfile b ψ) a δ := by
  intro y J z s hs
  let t : UnitAddCircle := (ψ (axialCirclePoint 0 y) : UnitAddCircle)
  let u (n : ℤ) := fourier (-n) t * z n
  have hNorm (n : ℤ) : ‖u n‖ = ‖z n‖ := by
    change ‖fourier (-n) t * z n‖ = _
    rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul]
  have hEntry (n m : ℤ) :
      axialSliceFourierCoeff b y (n - m) * (conj (u n) * u m) =
      axialSliceFourierCoeff (transportedAxialProfile b ψ) y (n - m) * (conj (z n) * z m) := by
    rw [transportedAxialProfile_axialSliceFourierCoeff b hψ]
    change _ = (fourier (n - m) t * axialSliceFourierCoeff b y (n - m)) * (conj (z n) * z m)
    simp only [u, map_mul, ← fourier_neg, neg_neg]
    rw [show (n - m) = n + (-m) by omega, fourier_add]
    ring
  have h := hGap y J u s hs
  simpa only [hNorm, sliceHalfPairing, hEntry] using h

private theorem mulSectorNorm_integrable (r : ℤ) (f : CellL2) :
    Integrable (fun y : TransverseCell => ‖transverseSectorForcing r f y‖^2) volume := by
  simpa only [← norm_sq_eq_re_inner (𝕜 := ℂ)] using
    (L2.integrable_inner (𝕜 := ℂ) (transverseSectorForcing r f) (transverseSectorForcing r f)).re

private theorem integral_sectorNorm_sq (r : ℤ) (f : CellL2) :
    (∫ y : TransverseCell, ‖transverseSectorForcing r f y‖^2) = ‖axialL2Projection r f‖^2 := by
  rw [← norm_transverseSectorForcing, norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner _ _)]
  simp only [← norm_sq_eq_re_inner (𝕜 := ℂ)]

private theorem sliceTerm_integrable (b : Cell → ℝ) (hb : Continuous b) (n m : ℤ)
    (u v : TransverseL2) :
    Integrable (fun y : TransverseCell => axialSliceFourierCoeff b y (n - m) * (conj (u y) * v y))
      volume := by
  let A : C(TransverseCell, ℂ) :=
    ⟨fun y => axialSliceFourierCoeff b y (n - m), axialSliceFourierCoeff_continuous b hb _⟩
  simpa only [RCLike.inner_apply', A, ContinuousMap.coe_mk] using
    (L2.integrable_inner (𝕜 := ℂ) u v).bdd_mul A.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall A.norm_coe_le_norm)

theorem AxialHalfGap.of_pointwise (b : Cell → ℝ) (hb : Continuous b) (a δ : ℝ)
    (h : PointwiseAxialHalfGap b a δ) : AxialHalfGap b hb a δ := by
  intro J f s hs
  let I := J.filter fun n => axialMomentumSign a n = s
  let z (n : ℤ) := transverseSectorForcing n (axialL2Projection n f)
  let P (n m : ℤ) (y : TransverseCell) : ℂ :=
    axialSliceFourierCoeff b y (n - m) * (conj (z n y) * z m y)
  let l (y : TransverseCell) := δ * ∑ n ∈ I, |Class60.axialMomentum a n| * ‖z n y‖^2
  let r (y : TransverseCell) :=
    ∑ n ∈ I, ∑ m ∈ I, s * (Class60.axialMomentum a n + Class60.axialMomentum a m) * (P n m y).re
  have hNorm (n : ℤ) :
      (∫ y : TransverseCell, ‖z n y‖^2) = ‖axialL2Projection n f‖^2 := by
    dsimp only [z]
    rw [integral_sectorNorm_sq, axialL2Projection_idempotent]
  have hP (n m : ℤ) : Integrable (P n m) volume := sliceTerm_integrable b hb n m (z n) (z m)
  have hL (n : ℤ) : Integrable (fun y : TransverseCell =>
    |Class60.axialMomentum a n| * ‖z n y‖^2) volume :=
    (mulSectorNorm_integrable n (axialL2Projection n f)).const_mul _
  have hR (n m : ℤ) : Integrable (fun y : TransverseCell =>
    s * (Class60.axialMomentum a n + Class60.axialMomentum a m) * (P n m y).re) volume :=
    (hP n m).re.const_mul _
  have hI : (∫ y, l y) ≤ ∫ y, r y := by
    apply integral_mono ((integrable_finsetSum I (fun n _ => hL n)).const_mul _)
      (integrable_finsetSum I (fun n _ => integrable_finsetSum I (fun m _ => hR n m)))
    intro y
    exact h y J (fun n => z n y) s hs
  calc
    _ = ∫ y, l y := by
      simp only [l, integral_const_mul, integral_finsetSum I (fun n _ => hL n), hNorm]
      rfl
    _ ≤ ∫ y, r y := hI
    _ = _ := by
      simp only [r, halfPairing, integral_finsetSum I (fun n _ =>
        integrable_finsetSum I (fun m _ => hR n m)), integral_finsetSum I (fun m _ => hR _ m),
        integral_const_mul]
      apply Finset.sum_congr rfl
      intro n _
      apply Finset.sum_congr rfl
      intro m _
      have hInt : (∫ y : TransverseCell, (P n m y).re) = (∫ y : TransverseCell, P n m y).re :=
        integral_re (hP n m)
      rw [hInt]
      have hm (r : ℤ) : AxialL2SupportedOn ({r} : Set ℤ) (axialL2Projection r f) := by
        simpa only [one_smul] using smul_axialL2Projection_support f r (1 : ℂ)
      rw [axialMultiplierRows, axialProfileMultiplier_pair_eq_slice b hb (hm n) (hm m)]

end PeriodicAcoustic.Class67
