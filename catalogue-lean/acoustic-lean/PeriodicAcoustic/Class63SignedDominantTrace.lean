import PeriodicAcoustic.Class63DominantJacobiExpansion
import PeriodicAcoustic.Class63TailChainReindex
import PeriodicAcoustic.Class56PositiveOuterReserve

/-! The literal exterior signed trace on each separate axial half. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class63

open Class37 Class52 Class56

attribute [local instance] circleHaarMeasureSpace

def exteriorSideSign (positive : Bool) : ℝ := if positive then 1 else -1

private theorem dominantFactor_support (positive : Bool) (f : CellL2)
    (hf : AxialL2SupportedOn (axialExteriorSide positive) f) :
    AxialL2SupportedOn (axialExteriorSide positive) (characterFactorValue (dominantTailDirection positive) 1 f) := by
  intro n hn
  have hq : (n-dominantTailDirection positive) 0 ∉ axialExteriorSide positive := by
    cases positive with
    | true =>
      change ¬ (2:ℤ) ≤ n 0 at hn
      change ¬ (2:ℤ) ≤ n 0-2
      omega
    | false =>
      change ¬ n 0 ≤ (-3:ℤ) at hn
      change ¬ n 0-(-2) ≤ (-3:ℤ)
      omega
  rw [characterFactorValue,add_apply,one_apply_eq_self,smul_apply,one_smul,← coefficientCLM_apply n,map_add]
  simp only [coefficientCLM_apply,characterL2Mul_coeff,hf n hn,hf _ hq,add_zero]

private theorem rowOutside (positive : Bool) (f : CellL2) (hF : AxialL2SupportedOn (axialExteriorSide positive) f)
    (r : ℤ) (hr : r ∉ axialExteriorSide positive) : axialL2Projection r f = 0 := by
  apply mFourierBasis.repr.injective
  rw [map_zero]
  apply lp.ext
  funext n
  rw [mFourierBasis_repr,axialL2Projection_coeff]
  by_cases hn : n 0 = r
  · rw [ite_eq_left hn,hF n (by simpa only [hn] using hr)]
    simp
  · simp [hn]

private theorem signedHalfShift_chain (positive : Bool) (offset k : ℕ) :
    exteriorSideSign positive*((tailChainLabel positive offset k:ℝ)+1/2) = 2*(5/4+(offset:ℝ)/2+k) := by
  cases positive <;> simp [exteriorSideSign,tailChainLabel] <;> ring

private theorem signedDominantWeight_chain (positive : Bool) (offset k : ℕ) :
    exteriorSideSign positive*((tailChainLabel positive offset k:ℝ)+1/2-(dominantTailDirection positive 0:ℝ)/2) =
      2*(5/4+(offset:ℝ)/2+k)-1 := by
  have h := signedHalfShift_chain positive offset k
  have hq : exteriorSideSign positive*(dominantTailDirection positive 0:ℝ)=2 := by
    cases positive <;> norm_num [exteriorSideSign,dominantTailDirection,Class49.g]
  rw [mul_sub, h, ← mul_div_assoc, hq]
  ring

private def chainDiagonal (positive : Bool) (offset : ℕ) (u : formGraph 0) : ℝ :=
  ∑' k : ℕ, 2*(5/4+(offset:ℝ)/2+k)*‖physicalTailChain positive offset u k‖^2

private theorem floorSplit (positive : Bool) (u : formGraph 0)
    (hu : AxialL2SupportedOn (axialExteriorSide positive) (formGraphValue 0 u)) :
    exteriorSideSign positive*(inner ℂ (formGraphValue 0 u) (halfShiftGraphMomentum u)).re =
      chainDiagonal positive 0 u+chainDiagonal positive 1 u := by
  have h := (halfShift_momentum_axialRows_hasSum u).mul_left (exteriorSideSign positive)
  rw [← h.tsum_eq,tsum_axialExteriorSide_eq_chain_sums positive _ h.summable (fun r hr => by
    simp only [rowOutside positive _ hu r hr,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero])]
  unfold chainDiagonal
  congr 1 <;> apply tsum_congr <;> intro k <;>
    rw [← mul_assoc,signedHalfShift_chain,physicalTailChain]

private def chainFactor (positive : Bool) (offset : ℕ) (u : formGraph 0) : ℝ :=
  (2*(5/4+(offset:ℝ)/2)-1)*‖physicalTailChain positive offset u 0‖^2+
    ∑' k : ℕ, (2*(5/4+(offset:ℝ)/2+k)+1)*
      ‖characterL2Mul (dominantTailDirection positive) (physicalTailChain positive offset u k)+
        physicalTailChain positive offset u (k+1)‖^2

private theorem dominantSplit (positive : Bool) (u : formGraph 0)
    (hu : AxialL2SupportedOn (axialExteriorSide positive) (formGraphValue 0 u)) :
    let q := dominantTailDirection positive
    let f := characterFactorValue q 1 (formGraphValue 0 u)
    exteriorSideSign positive*(inner ℂ f (characterFactorValue q 1 (halfShiftGraphMomentum u))).re =
      chainFactor positive 0 u+chainFactor positive 1 u := by
  dsimp only
  let q := dominantTailDirection positive
  let f := characterFactorValue q 1 (formGraphValue 0 u)
  let w (r : ℤ) := exteriorSideSign positive*(((r:ℝ)+1/2-(q 0:ℝ)/2)*‖axialL2Projection r f‖^2)
  have h := (dominantFactor_axialRows_hasSum positive u).mul_left (exteriorSideSign positive)
  change HasSum w _ at h
  rw [← h.tsum_eq,tsum_axialExteriorSide_eq_chain_sums positive w h.summable (fun r hr => by
    simp only [w,rowOutside positive f (dominantFactor_support positive _ hu) r hr,
      norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero])]
  have hOne (o : Fin 2) : (∑' k, w (tailChainLabel positive o.val k)) = chainFactor positive o.val u := by
    have hInjective : Function.Injective (tailChainLabel positive o.val) := by
      intro k l hkl
      have he : tailChainLabelInSide positive (o,k) = tailChainLabelInSide positive (o,l) := Subtype.ext hkl
      exact congrArg Prod.snd (tailChainLabelInSide_injective positive he)
    have ho : Summable (fun k => w (tailChainLabel positive o.val k)) := h.summable.comp_injective hInjective
    rw [ho.tsum_eq_zero_add]
    unfold chainFactor
    have hHead : w (tailChainLabel positive o.val 0) =
        (2*(5/4+(o.val:ℝ)/2)-1)*‖physicalTailChain positive o.val u 0‖^2 := by
      dsimp [w,q,f]
      rw [← mul_assoc,signedDominantWeight_chain,dominantPhysicalRow_head positive o.val o.isLt u hu]
      simp
    rw [hHead]
    congr 1
    apply tsum_congr
    intro k
    dsimp [w,q,f]
    rw [← mul_assoc,signedDominantWeight_chain,dominantPhysicalRow_succ]
    simp only [Nat.cast_succ]
    rw [add_comm (physicalTailChain positive o.val u (k+1))]
    ring
  exact congrArg₂ (·+·) (hOne 0) (hOne 1)

theorem signedPhysicalDominant_eq_chains (positive : Bool) (u : formGraph 0)
    (hu : AxialL2SupportedOn (axialExteriorSide positive) (formGraphValue 0 u)) :
    let q := dominantTailDirection positive
    let f := formGraphValue 0 u
    let p := halfShiftGraphMomentum u
    exteriorSideSign positive*((1/50)*(inner ℂ f p).re+(49/100)*
      (inner ℂ (characterFactorValue q 1 f) (characterFactorValue q 1 p)).re) =
      dominantJacobiSquareForm (5/4) (physicalTailChain positive 0 u) (characterL2Mul q)+
      dominantJacobiSquareForm (7/4) (physicalTailChain positive 1 u) (characterL2Mul q) := by
  dsimp only
  rw [mul_add,mul_left_comm (exteriorSideSign positive) (1/50:ℝ),
    mul_left_comm (exteriorSideSign positive) (49/100:ℝ),floorSplit positive u hu,dominantSplit positive u hu]
  unfold chainDiagonal chainFactor dominantJacobiSquareForm
  norm_num
  simp_rw [mul_assoc (49/100:ℝ),tsum_mul_left]
  ring

end PeriodicAcoustic.Class63
