import PeriodicAcoustic.PassiveSliceSobolev

/-! Fourier polynomials are dense jointly in passive values and their weak
derivatives, and truncation preserves zero mean. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped BigOperators Topology
namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

def extendPassiveIndex (P : Finset (Fin 3)) (n : PassiveIndex P) : Index :=
  fun i => if h : i ∈ P then n ⟨i,h⟩ else 0

@[simp] theorem restrict_extendPassiveIndex (P : Finset (Fin 3)) (n : PassiveIndex P) :
    restrictedPassiveIndex P (extendPassiveIndex P n) = n := by
  funext i
  simp [restrictedPassiveIndex,extendPassiveIndex,i.property]

theorem extendPassiveIndex_injective (P : Finset (Fin 3)) : Function.Injective (extendPassiveIndex P) :=
  (show Function.LeftInverse (restrictedPassiveIndex P) (extendPassiveIndex P) from restrict_extendPassiveIndex P).injective

def passiveTruncationTrialData {P : Finset (Fin 3)} (u : PassiveSobolevVector P)
    (S : Finset (PassiveIndex P)) : PassiveSliceTrialData :=
  (S.image (extendPassiveIndex P),fun n => mFourierCoeff u.val (restrictedPassiveIndex P n))

def passiveSobolevTruncation {P : Finset (Fin 3)} (u : PassiveSobolevVector P)
    (S : Finset (PassiveIndex P)) : PassiveSobolevVector P :=
  passiveTrialSobolev P (passiveTruncationTrialData u S)

theorem passiveSobolevTruncation_val {P : Finset (Fin 3)} (u : PassiveSobolevVector P)
    (S : Finset (PassiveIndex P)) : (passiveSobolevTruncation u S).val =
      ∑ n ∈ S, mFourierCoeff u.val n • mFourierBasis n := by
  simp only [passiveSobolevTruncation,passiveTrialSobolev,passiveFourierPolynomial,passiveTruncationTrialData]
  rw [Finset.sum_image (extendPassiveIndex_injective P).injOn]
  simp only [restrict_extendPassiveIndex]

theorem passiveSobolevTruncation_grad {P : Finset (Fin 3)} (u : PassiveSobolevVector P)
    (S : Finset (PassiveIndex P)) (i : PassiveCoordinate P) : (passiveSobolevTruncation u S).grad i =
      ∑ n ∈ S, mFourierCoeff (u.grad i) n • mFourierBasis n := by
  simp only [passiveSobolevTruncation,passiveTrialSobolev,passiveFourierPolynomial,passiveTruncationTrialData]
  rw [Finset.sum_image (extendPassiveIndex_injective P).injOn]
  simp only [restrict_extendPassiveIndex,u.grad_coeff]

theorem tendsto_passiveSobolevTruncation_val {P : Finset (Fin 3)} (u : PassiveSobolevVector P) :
    Tendsto (fun S => (passiveSobolevTruncation u S).val) atTop (𝓝 u.val) := by
  simp only [passiveSobolevTruncation_val]
  change HasSum (fun n : PassiveIndex P => mFourierCoeff u.val n • mFourierBasis n) u.val
  simpa only [mFourierBasis_repr] using mFourierBasis.hasSum_repr u.val

theorem tendsto_passiveSobolevTruncation_grad {P : Finset (Fin 3)} (u : PassiveSobolevVector P)
    (i : PassiveCoordinate P) : Tendsto (fun S => (passiveSobolevTruncation u S).grad i) atTop (𝓝 (u.grad i)) := by
  simp only [passiveSobolevTruncation_grad]
  change HasSum (fun n : PassiveIndex P => mFourierCoeff (u.grad i) n • mFourierBasis n) (u.grad i)
  simpa only [mFourierBasis_repr] using mFourierBasis.hasSum_repr (u.grad i)

theorem passiveSobolevTruncation_zero_mean {P : Finset (Fin 3)} (u : PassiveSobolevVector P)
    (hu : mFourierCoeff u.val 0 = 0) (S : Finset (PassiveIndex P)) :
    mFourierCoeff (passiveSobolevTruncation u S).val 0 = 0 := by
  change mFourierCoeff (passiveFourierPolynomial P (passiveTruncationTrialData u S)) 0 = 0
  rw [passiveFourierPolynomial_coeff]
  apply Finset.sum_eq_zero
  intro n _
  split_ifs with hn
  · change mFourierCoeff u.val (restrictedPassiveIndex P n) = 0
    rw [← hn,hu]
  · rfl

theorem passiveTruncationTrialData_zero_mean {P : Finset (Fin 3)} (u : PassiveSobolevVector P)
    (hu : mFourierCoeff u.val 0 = 0) (S : Finset (PassiveIndex P)) :
    (∫ y, passiveTrialValue P (passiveTruncationTrialData u S) y) = 0 := by
  have h := passiveSobolevTruncation_zero_mean u hu S
  simp only [mFourierCoeff,neg_zero,mFourier_zero,ContinuousMap.one_apply,one_smul] at h
  exact (integral_congr_ae (passiveTrialSobolev_ae_value P (passiveTruncationTrialData u S))).symm.trans h

theorem passiveTruncationTrialData_eventually_pos_mass {P : Finset (Fin 3)} (u : PassiveSobolevVector P)
    (hu : u.val ≠ 0) : ∀ᶠ S : Finset (PassiveIndex P) in atTop,
      0 < passiveTrialMass P (passiveTruncationTrialData u S) := by
  have hp := ((tendsto_passiveSobolevTruncation_val u).norm.pow 2).eventually
    (lt_mem_nhds (sq_pos_of_pos (norm_pos_iff.mpr hu)))
  filter_upwards [hp] with S hS
  rw [← passiveTrialSobolev_mass]
  exact hS

end PeriodicAcoustic
