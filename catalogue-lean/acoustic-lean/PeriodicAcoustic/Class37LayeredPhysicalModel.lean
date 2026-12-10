import PeriodicAcoustic.Class37LayeredChannelRestriction
import PeriodicAcoustic.Class37LayeredOpticalRows
import PeriodicAcoustic.Class37LayeredPhysicalInclusion
import PeriodicAcoustic.Class37LayeredThinBandAdapter
import Mathlib.Algebra.Order.ToIntervalMod

/-! The optical reduction and Fourier rows produce the actual
one-dimensional coefficient model of a smooth layered transverse field. -/

noncomputable section

set_option maxHeartbeats 3000000

open MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff InnerProductSpace Matrix

namespace PeriodicAcoustic.Class37

open Class35 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem layeredOpticalPaddedField_eq_stationary (a : UnitAddCircle → ℝ) (d m σ : ℝ) :
    layeredOpticalPaddedField a d m σ = stationaryField (fun _ => d) (layeredOpticalMatrix a m σ) 0 := rfl

private theorem exists_mode_coeff_ne_zero (u : CellL2) (hu : u ≠ 0) :
    ∃ n : Index, mFourierCoeff u n ≠ 0 := by
  by_contra! h
  apply hu
  apply mFourierBasis.repr.injective
  rw [map_zero]
  apply lp.ext
  funext n
  simpa only [mFourierBasis_repr,lp.coeFn_zero,Pi.zero_apply] using h n

private theorem exists_normalized_second_phase (v : ℝ) :
    ∃ l : ℤ, v+2*Real.pi*(l : ℝ) ∈ Ioc 0 (2*Real.pi) := by
  let p := 2*Real.pi
  have hp : 0 < p := by dsimp [p]; positivity
  refine ⟨-toIocDiv hp 0 v,?_⟩
  have h := sub_toIocDiv_zsmul_mem_Ioc hp 0 v
  rw [zero_add,zsmul_eq_mul] at h
  convert h using 2
  push_cast
  dsimp [p]
  ring

private theorem circleRow_eq {σ : ℝ} (hσ : 0 ≤ σ) (η q E : ℝ) (s : ℤ)
    (T U : LayeredCircleL2 →L[ℂ] LayeredCircleL2) (w : LayeredCircleL2)
    (hrow : ((σ*(η+2*Real.pi*(s : ℝ))^2-E : ℝ) : ℂ)*fourierBasis.repr w s +
      (q : ℂ)^2*fourierBasis.repr (U w) s + fourierBasis.repr (T w) s = 0) :
    ((layeredFreeKinetic (2*Real.pi) (Real.sqrt σ) η s-E : ℝ) : ℂ)*fourierBasis.repr w s +
      fourierBasis.repr ((T+((q^2 : ℝ) : ℂ) • U) w) s = 0 := by
  have hsum : fourierBasis.repr ((T+(q^2 : ℂ) • U) w) s =
      fourierBasis.repr (T w) s + (q : ℂ)^2*fourierBasis.repr (U w) s := by
    rw [add_apply,smul_apply,map_add,map_smul]
    rfl
  rw [layeredFreeKinetic,Real.sq_sqrt hσ,Complex.ofReal_pow,hsum]
  have assoc (x y z : ℂ) : x+(z+y) = x+y+z := by ring
  exact (assoc _ _ _).trans hrow

/-- A physical transverse channel produces a nonzero solution of
the bounded affine coefficient equation at the same energy. -/
theorem exists_layeredChannelModel_of_smooth (B J F : UnitAddCircle → ℝ)
    (hB : ContDiff ℝ ∞ (fun t : ℝ => B (t : UnitAddCircle)))
    (hJ : ContDiff ℝ ∞ (fun t : ℝ => J (t : UnitAddCircle)))
    (hF : ContDiff ℝ ∞ (fun t : ℝ => F (t : UnitAddCircle)))
    (hFpos : ∀ z, 0 < F z) :
    ∃ (a V : UnitAddCircle → ℝ) (ha : Continuous a) (hV : Continuous V),
      (∀ c : ℝ, (∀ z, c ≤ layeredPerpendicularConductivity B J F z) → ∀ z, c ≤ a z) ∧
      (∀ c : ℝ, (∀ z, layeredPerpendicularConductivity B J F z ≤ c) → ∀ z, a z ≤ c) ∧
      0 < layeredOpticalStrength F ∧
      LayeredChannelModel (layeredTransverseMatrix B J F) fourierBasis (Real.sqrt (layeredOpticalStrength F))
        (layeredCirclePotential V hV) (layeredCirclePotential a ha) (fun q => layeredMeanSlope J F*q) := by
  obtain ⟨a,V,hV,has,ha,hlo,hhi,hσ,htransfer⟩ :=
    exists_layeredOptical_fixedMass_of_transverseWeakPresent B J F hB hJ hF hFpos
  refine ⟨a,V,ha,hV,hlo,hhi,hσ,fun b _ E hE => ?_⟩
  let σ := layeredOpticalStrength F
  let m := layeredMeanSlope J F
  let P : CellL2 →L[ℂ] CellL2 :=
    potentialOperator (fun x : Cell => V (x 2)) (continuous_boundedPotential (hV.comp (continuous_apply 2)))
  let k := linkedPhase b 0 0
  have hp : PresentWithPotential (layeredOpticalPaddedField a 0 m σ) P k E := htransfer b E hE
  rw [layeredOpticalPaddedField_eq_stationary] at hp
  obtain ⟨u,hu,heq⟩ := hp
  obtain ⟨n,hn⟩ := exists_mode_coeff_ne_zero u.val hu
  let r := n 0
  let j := n 1
  let q := b 0+2*Real.pi*(j : ℝ)
  obtain ⟨l,hl⟩ := exists_normalized_second_phase (b 1+m*q)
  let η := b 1+2*Real.pi*(l : ℝ)+m*q
  have hη : η ∈ Ioc 0 (2*Real.pi) := by
    convert hl using 1
    dsimp [η]
    ring
  let w := layeredChannelRestriction r j l u.val
  have hw : w ≠ 0 := by
    intro hz
    have hc := layeredChannelRestriction_coeff r j l (n 2-l) u.val
    change fourierBasis.repr w (n 2-l) = _ at hc
    have he : (![r,j,l+(n 2-l)] : Index) = n := by
      funext i
      fin_cases i <;> simp [r,j]
    rw [he,hz,map_zero,lp.coeFn_zero,Pi.zero_apply] at hc
    exact hn hc.symm
  refine ⟨j,l,hη,w,hw,fun s => ?_⟩
  let i : Index := ![r,j,l+s]
  have hrow := layeredOpticalPadded_weak_row a has (0 : ℝ) m σ k P E u heq i
  have hp₁ : momentum k i 1 = q := by
    change 2*Real.pi*(j : ℝ)+(b 0-0*0) = _
    simp [q,add_comm]
  have hp₂ : m*momentum k i 1+momentum k i 2 = η+2*Real.pi*(s : ℝ) := by
    rw [hp₁]
    change m*q+(2*Real.pi*((l+s : ℤ) : ℝ)+(b 1-0*0)) = _
    push_cast
    dsimp [η]
    ring
  have hav : mFourierCoeff (layeredOpticalLastMultiplier a has u.val) i =
      fourierBasis.repr (layeredCirclePotential a ha w) s := by
    rw [← layeredChannelRestriction_coeff r j l s]
    exact congrArg (fun z : LayeredCircleL2 => fourierBasis.repr z s)
      (layeredChannelRestriction_potential a ha r j l u.val)
  have hVv : mFourierCoeff (P u.val) i =
      fourierBasis.repr (layeredCirclePotential V hV w) s := by
    rw [← layeredChannelRestriction_coeff r j l s]
    exact congrArg (fun z : LayeredCircleL2 => fourierBasis.repr z s)
      (layeredChannelRestriction_potential V hV r j l u.val)
  have hwv : mFourierCoeff u.val i = fourierBasis.repr w s :=
    (layeredChannelRestriction_coeff r j l s u.val).symm
  have hnormalized :=
    calc
      ((σ*(η+2*Real.pi*(s : ℝ))^2-E : ℝ) : ℂ)*fourierBasis.repr w s +
        (q : ℂ)^2*fourierBasis.repr (layeredCirclePotential a ha w) s +
        fourierBasis.repr (layeredCirclePotential V hV w) s =
          ((0*(momentum k i 0)^2+σ*(m*momentum k i 1+momentum k i 2)^2-E : ℝ) : ℂ)*
            mFourierCoeff u.val i +
            (momentum k i 1 : ℂ)^2*mFourierCoeff (layeredOpticalLastMultiplier a has u.val) i +
            mFourierCoeff (P u.val) i := by
        rw [hp₂,hp₁,zero_mul,zero_add,hav,hVv,hwv]
      _ = 0 := hrow
  exact circleRow_eq hσ.le η q E s (layeredCirclePotential V hV) (layeredCirclePotential a ha) w hnormalized

end PeriodicAcoustic.Class37
