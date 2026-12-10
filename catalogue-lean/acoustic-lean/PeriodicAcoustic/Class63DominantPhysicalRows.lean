import PeriodicAcoustic.Class63PhysicalJacobiSeries
import PeriodicAcoustic.Class56NegativeSquareSigns

/-! Exact physical axial rows and Parseval weights of the dominant square. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class63

open Class37 Class56

attribute [local instance] circleHaarMeasureSpace

def axialExteriorSide (positive : Bool) : Set ℤ :=
  if positive then Set.Ici 2 else Set.Iic (-3)

private theorem projection_zero_of_supported_outside (S : Set ℤ) {f : CellL2}
    (hf : AxialL2SupportedOn S f) {r : ℤ} (hr : r ∉ S) : axialL2Projection r f = 0 := by
  apply mFourierBasis.repr.injective
  rw [map_zero]
  apply lp.ext
  funext n
  rw [mFourierBasis_repr,axialL2Projection_coeff]
  by_cases hn : n 0 = r
  · rw [ite_eq_left hn,hf n (by simpa only [hn] using hr)]
    simp
  · simp [hn]

private theorem tailChainLabel_shift (positive : Bool) (offset k : ℕ) :
    tailChainLabel positive offset (k+1)-(dominantTailDirection positive) 0 =
      tailChainLabel positive offset k := by
  cases positive with
  | true =>
    change 2+(offset:ℤ)+2*(↑(k+1):ℤ)-2 = 2+(offset:ℤ)+2*(k:ℤ)
    omega
  | false =>
    change -3-(offset:ℤ)-2*(↑(k+1):ℤ)-(-2) = -3-(offset:ℤ)-2*(k:ℤ)
    omega

theorem dominantPhysicalRow_succ (positive : Bool) (offset : ℕ) (u : formGraph 0) (k : ℕ) :
    axialL2Projection (tailChainLabel positive offset (k+1))
        (characterFactorValue (dominantTailDirection positive) 1 (formGraphValue 0 u)) =
      physicalTailChain positive offset u (k+1)+
        characterL2Mul (dominantTailDirection positive) (physicalTailChain positive offset u k) := by
  rw [axialL2Projection_characterFactor,tailChainLabel_shift,one_smul,physicalTailChain,physicalTailChain]

theorem dominantPhysicalRow_head (positive : Bool) (offset : ℕ) (ho : offset < 2) (u : formGraph 0)
    (hu : AxialL2SupportedOn (axialExteriorSide positive) (formGraphValue 0 u)) :
    axialL2Projection (tailChainLabel positive offset 0)
        (characterFactorValue (dominantTailDirection positive) 1 (formGraphValue 0 u)) =
      physicalTailChain positive offset u 0 := by
  have ho' : tailChainLabel positive offset 0-(dominantTailDirection positive) 0 ∉ axialExteriorSide positive := by
    cases positive with
    | true =>
      change ¬ (2:ℤ) ≤ 2+(offset:ℤ)+2*(0:ℤ)-2
      omega
    | false =>
      change ¬ -3-(offset:ℤ)-2*(0:ℤ)-(-2) ≤ (-3:ℤ)
      omega
  rw [axialL2Projection_characterFactor,projection_zero_of_supported_outside _ hu ho',
    map_zero,smul_zero,add_zero,physicalTailChain]

theorem axialRowWeighted_hasSum (f : CellL2) (w : ℤ → ℝ) {c : ℝ}
    (h : HasSum (fun n : Index => w (n 0)*‖mFourierCoeff f n‖^2) c) :
    HasSum (fun r : ℤ => w r*‖axialL2Projection r f‖^2) c := by
  apply (h.tsum_fiberwise (fun n => n 0)).congr_fun
  intro r
  rw [tsum_subtype ((fun n : Index => n 0) ⁻¹' {r}) (fun n : Index => w (n 0)*‖mFourierCoeff f n‖^2),
    ← mass_eq_norm, mass, ← tsum_mul_left]
  apply tsum_congr
  intro n
  by_cases hn : n 0 = r <;> simp [Set.indicator,axialL2Projection_coeff,hn]

theorem halfShift_momentum_axialRows_hasSum (u : formGraph 0) :
    HasSum (fun r : ℤ => ((r:ℝ)+1/2)*‖axialL2Projection r (formGraphValue 0 u)‖^2)
      (inner ℂ (formGraphValue 0 u) (halfShiftGraphMomentum u)).re :=
  axialRowWeighted_hasSum _ _ (halfShiftGraphMomentum_real_hasSum u)

theorem dominantFactor_axialRows_hasSum (positive : Bool) (u : formGraph 0) :
    let q := dominantTailDirection positive
    let f := characterFactorValue q 1 (formGraphValue 0 u)
    HasSum (fun r : ℤ => ((r:ℝ)+1/2-(q 0:ℝ)/2)*‖axialL2Projection r f‖^2)
      (inner ℂ f (characterFactorValue q 1 (halfShiftGraphMomentum u))).re := by
  dsimp only
  exact axialRowWeighted_hasSum _ _ (characterFactor_normalized_momentum_hasSum _ 1 (by norm_num) u)

end PeriodicAcoustic.Class63
