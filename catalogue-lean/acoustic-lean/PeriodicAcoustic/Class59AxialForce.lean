import PeriodicAcoustic.Class59AxialHopData
import PeriodicAcoustic.Class59PhysicalBlockFourier
import PeriodicAcoustic.Class59ReflectedPairSchur
import PeriodicAcoustic.Class59PairErrorAssembly

/-! The bounded axial forcing of the normalized retained rows, assembled
from the exact material displacements before estimating the reflected
row pairs. -/

noncomputable section

open UnitAddTorus
open scoped ENNReal BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class59

def scalarAxialFourier (r : ℤ) (f : CellL2) : TransverseBlockL2 ℂ := by
  refine ⟨fun m => mFourierCoeff f (Fin.cons r m), memℓp_gen ?_⟩
  have hi : Function.Injective (fun m : TransverseMode => (Fin.cons r m : Index)) := by
    intro x y h
    simpa only [Fin.tail_cons] using congrArg Fin.tail h
  have h := (hasSum_sq_mFourierCoeff f).summable.comp_injective hi
  simpa only [Function.comp_def, ENNReal.toReal_ofNat, Real.rpow_two] using h

@[simp] theorem scalarAxialFourier_apply (r : ℤ) (f : CellL2) (m : TransverseMode) :
    scalarAxialFourier r f m = mFourierCoeff f (Fin.cons r m) := rfl

private def scalarTranslation (q : TransverseMode) : TransverseBlockL2 ℂ →L[ℂ] TransverseBlockL2 ℂ :=
  transverseBlockShift q (fun _ => ContinuousLinearMap.id ℂ ℂ) 1
    (fun _ => ContinuousLinearMap.norm_id_le)

@[simp] private theorem scalarTranslation_apply (q : TransverseMode) (u : TransverseBlockL2 ℂ)
    (m : TransverseMode) : scalarTranslation q u m = u (m-q) := rfl

private theorem scalarTranslation_norm_le (q : TransverseMode) (u : TransverseBlockL2 ℂ) :
    ‖scalarTranslation q u‖ ≤ ‖u‖ := by
  have h := (scalarTranslation q).le_of_opNorm_le
    (by unfold scalarTranslation; exact transverseBlockShift_opNorm_le _ _ _ _) u
  simpa only [one_mul] using h

/-- Contribution of the axial input row r to output row n. -/
def axialInputForce (n r : ℤ) (f : CellL2) : TransverseBlockL2 ℂ :=
  (normalizedAxialMomentum n * normalizedAxialMomentum r) •
    ∑ a : AxialHop, if axialHopLabel a 0 = n-r then
      Class49.tensor.coefficient (axialHopLabel a) 0 0 •
        scalarTranslation (Fin.tail (axialHopLabel a)) (scalarAxialFourier r f)
    else 0

theorem axialInputForce_apply (n r : ℤ) (f : CellL2) (m : TransverseMode) :
    axialInputForce n r f m =
      ∑ a : AxialHop, if axialHopLabel a 0 = n-r then
        normalizedAxialMomentum n * Class49.tensor.coefficient (axialHopLabel a) 0 0 *
          normalizedAxialMomentum r * mFourierCoeff f (Fin.cons r (m-Fin.tail (axialHopLabel a)))
      else 0 := by
  simp only [axialInputForce, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_sum, Finset.sum_apply,
    smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : axialHopLabel a 0 = n-r
  · simp [h]
    ring
  · simp [h]

theorem axialInputForce_norm_le (n r : ℤ) (f : CellL2) :
    ‖axialInputForce n r f‖ ≤ ‖normalizedAxialMomentum n‖ * ‖normalizedAxialMomentum r‖ *
      (axialHarmonicQ (n-r).natAbs : ℝ) * ‖scalarAxialFourier r f‖ := by
  let u := scalarAxialFourier r f
  let M (a : AxialHop) : TransverseBlockL2 ℂ :=
    if axialHopLabel a 0 = n-r then Class49.tensor.coefficient (axialHopLabel a) 0 0 •
      scalarTranslation (Fin.tail (axialHopLabel a)) u else 0
  have h (a : AxialHop) : ‖M a‖ ≤
      ((if axialHopLabel a 0 = n-r then axialHopWeightQ a else 0 : ℚ) : ℝ) * ‖u‖ := by
    by_cases he : axialHopLabel a 0 = n-r
    · simp only [M, he, ite_true, norm_smul, axialHopWeightQ_eq_norm]
      exact mul_le_mul_of_nonneg_left (scalarTranslation_norm_le _ _) (norm_nonneg _)
    · simp [M, he]
  have hsum : ‖∑ a, M a‖ ≤ (axialHarmonicQ (n-r).natAbs : ℝ) * ‖u‖ := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun a _ => h a)).trans_eq ?_)
    rw [← Finset.sum_mul, ← Rat.cast_sum, axialHopWeightQ_sum]
  change ‖(normalizedAxialMomentum n * normalizedAxialMomentum r) • (∑ a, M a)‖ ≤ _
  rw [norm_smul, norm_mul, mul_assoc (‖normalizedAxialMomentum n‖ * ‖normalizedAxialMomentum r‖)]
  exact mul_le_mul_of_nonneg_left hsum (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Assemble finitely many scalar transverse sequences into a Hilbert block. -/
def assembleAxialBlock {ι : Type*} [Fintype ι]
    (u : ι × Bool → TransverseBlockL2 ℂ) : ReflectedBlocks ι := by
  let f (m : TransverseMode) : ReflectedFiber ι := WithLp.toLp 2 (fun i => u i m)
  refine ⟨f, memℓp_gen ?_⟩
  have h : Summable (fun m => ∑ i : ι × Bool, ‖u i m‖ ^ 2) :=
    summable_sum (fun i _ => transverseBlock_summable_sq (u i))
  simpa only [f, ENNReal.toReal_ofNat, Real.rpow_two, EuclideanSpace.norm_sq_eq, PiLp.toLp_apply] using h

@[simp] theorem assembleAxialBlock_apply {ι : Type*} [Fintype ι]
    (u : ι × Bool → TransverseBlockL2 ℂ) (m : TransverseMode) (i : ι × Bool) :
    assembleAxialBlock u m i = u i m := rfl

theorem transverseCoordinate_assemble {ι : Type*} [Fintype ι]
    (u : ι × Bool → TransverseBlockL2 ℂ) (i : ι × Bool) :
    transverseCoordinate i (assembleAxialBlock u) = u i := by
  apply lp.ext
  funext m
  rfl

/-- The twelve input axial rows needed by the eight retained equations. -/
def extendedPhysicalFourier (f : CellL2) : ReflectedBlocks (Fin 6) :=
  physicalAxialBlockFourier (fun a : Fin 6 × Bool => reflectedRow a.1 a.2) f

theorem extendedPhysicalFourier_coordinate (f : CellL2) (j : Fin 6) (t : Bool) :
    transverseCoordinate (j,t) (extendedPhysicalFourier f) = scalarAxialFourier (reflectedRow j t) f := by
  apply lp.ext
  funext m
  rfl

theorem extendedPhysicalFourier_pair_norm (f : CellL2) (j : Fin 6) :
    ‖transversePair j (extendedPhysicalFourier f)‖ = axialPairNorm f j := by
  have h : transversePair j (extendedPhysicalFourier f) = physicalAxialBlockFourier (reflectedRow j) f := by
    apply lp.ext
    funext m
    ext t
    rfl
  rw [h, physicalReflectedPairFourier_norm]

theorem retainedPhysicalFourier_pair_norm (f : CellL2) (j : Fin 4) :
    ‖transversePair j (retainedPhysicalFourier f)‖ = axialPairNorm f (j.castAdd 2) := by
  have h : transversePair j (retainedPhysicalFourier f) =
      physicalAxialBlockFourier (reflectedRow (j.castAdd 2)) f := by
    apply lp.ext
    funext m
    ext t
    rfl
  rw [h, physicalReflectedPairFourier_norm]

/-- The actual axial forcing, assembled on the eight retained output rows. -/
def retainedAxialForce (f : CellL2) : ReflectedBlocks (Fin 4) :=
  assembleAxialBlock (fun i => ∑ j : Fin 6, ∑ t : Bool,
    axialInputForce (reflectedRow i.1 i.2) (reflectedRow j t) f)

theorem retainedAxialForce_coordinate (f : CellL2) (i : Fin 4) (s : Bool) :
    transverseCoordinate (i,s) (retainedAxialForce f) =
      ∑ j : Fin 6, ∑ t : Bool, axialInputForce (reflectedRow i s) (reflectedRow j t) f :=
  transverseCoordinate_assemble _ _

end PeriodicAcoustic.Class59
