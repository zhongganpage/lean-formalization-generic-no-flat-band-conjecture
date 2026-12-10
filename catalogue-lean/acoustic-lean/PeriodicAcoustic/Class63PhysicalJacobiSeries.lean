import PeriodicAcoustic.Class63TailJacobiLimit
import PeriodicAcoustic.Class37AxialWeightedMass
import PeriodicAcoustic.Class56DominantRowSigns
import PeriodicAcoustic.Class38LayeredPhysicalCross

/-! The source's four reflected chains and their summable physical graph series. -/

noncomputable section

open UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class63

open Class37 Class38

attribute [local instance] circleHaarMeasureSpace

theorem summable_halfShiftAxialRowMass (u : formGraph 0) :
    Summable fun r : ℤ => |(r:ℝ)+1/2| * ‖axialL2Projection r (formGraphValue 0 u)‖^2 := by
  let f := formGraphValue 0 u
  have hπ : 0 < (2*Real.pi : ℝ) := mul_pos (by norm_num) Real.pi_pos
  have hW : Summable fun r : ℤ => |(r:ℝ)| * ‖axialL2Projection r f‖^2 := by
    have h := (hasSum_axialLabelWeightedMass u).summable.mul_left ((2*Real.pi)⁻¹)
    simpa only [axialLabelMomentum,abs_mul,abs_of_pos hπ,← mul_assoc,inv_mul_cancel₀ hπ.ne',one_mul] using h
  have hS := hW.add (axialL2Projection_norm_hasSum f).summable
  apply Summable.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)) _ hS
  intro r
  change |(r:ℝ)+1/2| * ‖axialL2Projection r f‖^2 ≤ |(r:ℝ)| * ‖axialL2Projection r f‖^2+‖axialL2Projection r f‖^2
  rw [← add_one_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have h := abs_add_le (r:ℝ) (1/2:ℝ)
  norm_num at h
  linarith only [h]

/-- The two positive axial chains begin at 2 and 3. Their reflected
chains begin at −3 and −4. -/
def tailChainLabel (positive : Bool) (offset k : ℕ) : ℤ :=
  if positive then 2+(offset:ℤ)+2*(k:ℤ) else -3-(offset:ℤ)-2*(k:ℤ)

private theorem tailChainLabel_injective (positive : Bool) (offset : ℕ) :
    Function.Injective (tailChainLabel positive offset) := by
  intro k l h
  cases positive <;> simp [tailChainLabel] at h <;> omega

theorem tailChainLabel_abs_halfShift (positive : Bool) (offset k : ℕ) :
    |(tailChainLabel positive offset k:ℝ)+1/2| = 2*(5/4+(offset:ℝ)/2+k) := by
  cases positive with
  | false =>
    simp only [tailChainLabel,Bool.false_eq_true,ite_false]
    push_cast
    have h : (-3:ℝ)-(offset:ℝ)-2*(k:ℝ)+1/2 ≤ 0 := by
      linarith only [Nat.cast_nonneg (α := ℝ) offset, Nat.cast_nonneg (α := ℝ) k]
    rw [abs_of_nonpos h]
    ring
  | true =>
    simp only [tailChainLabel,ite_true]
    push_cast
    rw [abs_of_nonneg (by positivity)]
    ring

def physicalTailChain (positive : Bool) (offset : ℕ) (u : formGraph 0) (k : ℕ) : CellL2 :=
  axialL2Projection (tailChainLabel positive offset k) (formGraphValue 0 u)

def dominantTailDirection (positive : Bool) : Index :=
  if positive then Class49.g 2 0 1 else -(Class49.g 2 0 1)

def physicalTailEdgePair (positive : Bool) (offset : ℕ) (u : formGraph 0) (k : ℕ) : ℝ :=
  (inner ℂ (characterL2Mul (dominantTailDirection positive) (physicalTailChain positive offset u k))
    (physicalTailChain positive offset u (k+1))).re

theorem physicalTailEdgePair_abs_le (positive : Bool) (offset : ℕ) (u : formGraph 0) (k : ℕ) :
    |physicalTailEdgePair positive offset u k| ≤
      ‖physicalTailChain positive offset u k‖*‖physicalTailChain positive offset u (k+1)‖ := by
  unfold physicalTailEdgePair
  exact (Complex.abs_re_le_norm _).trans (by rw [← characterL2Mul_norm_eq (dominantTailDirection positive)
    (physicalTailChain positive offset u k)]; exact norm_inner_le_norm _ _)

theorem physicalTailChain_diagonal_summable (positive : Bool) (offset : ℕ) (u : formGraph 0) :
    Summable fun k : ℕ => 2*(5/4+(offset:ℝ)/2+k)*‖physicalTailChain positive offset u k‖^2 := by
  have h := (summable_halfShiftAxialRowMass u).comp_injective (tailChainLabel_injective positive offset)
  simpa only [Function.comp_def,tailChainLabel_abs_halfShift,physicalTailChain] using h

theorem tailJacobiEdge_summable_of_diagonal {x : ℝ} (hx : (5/4:ℝ) ≤ x)
    {H : Type*} [SeminormedAddCommGroup H] (v : ℕ → H) (p : ℕ → ℝ)
    (hPair : ∀ k, |p k| ≤ ‖v k‖*‖v (k+1)‖)
    (hDiag : Summable fun k : ℕ => 2*(x+k)*‖v k‖^2) :
    Summable fun k : ℕ => 2*tailJacobiEdge (x+k)*p k := by
  have h := hDiag.add (hDiag.comp_injective Nat.succ_injective)
  apply h.of_norm_bounded
  intro k
  let a := ‖v k‖
  let b := ‖v (k+1)‖
  let d := 2*(x+(k:ℝ))
  let c := tailJacobiEdge (x+k)
  have hxk : (5/4:ℝ) ≤ x+k := hx.trans (le_add_of_nonneg_right (Nat.cast_nonneg k))
  have hc : 0 ≤ c := by unfold c tailJacobiEdge; linarith only [hxk]
  have hcd : c ≤ d := by unfold c d tailJacobiEdge; linarith only [hxk]
  have hd : 0 ≤ d := hc.trans hcd
  change ‖2*c*p k‖ ≤ d*a^2+(2*(x+((k+1:ℕ):ℝ)))*b^2
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (mul_nonneg (by norm_num) hc),Nat.cast_succ]
  have hPair' := mul_le_mul_of_nonneg_left (hPair k) (show 0 ≤ 2*c by positivity)
  have hYoung : 2*(a*b) ≤ a^2+b^2 := by nlinarith only [sq_nonneg (a-b)]
  have hMain := mul_le_mul_of_nonneg_left hYoung hc
  have hUpper := mul_le_mul_of_nonneg_right hcd (add_nonneg (sq_nonneg a) (sq_nonneg b))
  change 2*c*|p k| ≤ _
  change 2*c*|p k| ≤ 2*c*(a*b) at hPair'
  have hd' : 2*(x+((k:ℝ)+1)) = d+2 := by unfold d; ring
  rw [hd']
  nlinarith only [hPair',hMain,hUpper,sq_nonneg b,hd]

theorem physicalTailChain_edge_summable (positive : Bool) (offset : ℕ) (u : formGraph 0) :
    Summable fun k : ℕ => 2*tailJacobiEdge (5/4+(offset:ℝ)/2+k)*physicalTailEdgePair positive offset u k :=
  tailJacobiEdge_summable_of_diagonal (le_add_of_nonneg_right (by positivity))
    (physicalTailChain positive offset u) (physicalTailEdgePair positive offset u)
    (physicalTailEdgePair_abs_le positive offset u) (physicalTailChain_diagonal_summable positive offset u)

end PeriodicAcoustic.Class63
