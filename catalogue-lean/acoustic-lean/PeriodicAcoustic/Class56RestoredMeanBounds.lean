import PeriodicAcoustic.Class56ReferenceCrossing
import PeriodicAcoustic.Class56DominantRowSigns
import PeriodicAcoustic.Class39HalfShiftSign

/-! The restored adjacent mean links have their exact signed costs
on the physical row values. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Class56

open Class37 Class38 Class39 Class49

attribute [local instance] circleHaarMeasureSpace

private theorem axialCharacter_reverse (r m : ℤ) :
    -(g (r-m) 0 0) = g (m-r) 0 0 := by
  funext j
  fin_cases j <;> simp [g]

private theorem axialCharacter_projection (r m : ℤ) (f : CellL2) :
    axialL2Projection r (characterL2Mul (g (r-m) 0 0) (axialL2Projection m f)) =
      characterL2Mul (g (r-m) 0 0) (axialL2Projection m f) := by
  rw [axialL2Projection_character_shift]
  have hr : r-g (r-m) 0 0 0 = m := by
    change r-(r-m) = m
    omega
  rw [hr,axialL2Projection_idempotent]

private def adjacentPair (r m : ℤ) := restoredMeanHop r m+restoredMeanHop m r

private def unsignedRowPair (r m : ℤ) (f : CellL2) : ℂ :=
  inner ℂ (axialL2Projection r f) (characterL2Mul (g (r-m) 0 0) (axialL2Projection m f))

private theorem unsignedRowPair_reverse (r m : ℤ) (f : CellL2) :
    unsignedRowPair m r f = conj (unsignedRowPair r m f) := by
  unfold unsignedRowPair
  rw [characterL2Mul_inner_move,axialCharacter_reverse,inner_conj_symm]

private theorem unsignedRowPair_norm_le (r m : ℤ) (f : CellL2) :
    ‖unsignedRowPair r m f‖ ≤
      (‖axialL2Projection r f‖^2+‖axialL2Projection m f‖^2)/2 := by
  unfold unsignedRowPair
  refine (norm_inner_le_norm _ _).trans ?_
  rw [characterL2Mul_norm_eq]
  nlinarith only [sq_nonneg (‖axialL2Projection r f‖-‖axialL2Projection m f‖)]

private theorem restoredMeanHop_signed_pairing (r m : ℤ) (u v : CellL2) (s : ℝ)
    (hs : axialL2Projection r v = (s:ℂ) • axialL2Projection r u) :
    inner ℂ v (restoredMeanHop r m u) =
      ((-3/40:ℂ)*shiftedAxialMomentum r*shiftedAxialMomentum m)*(s:ℂ)*unsignedRowPair r m u := by
  simp only [restoredMeanHop,smul_apply,ContinuousLinearMap.comp_apply,inner_smul_right]
  nth_rewrite 1 [← axialCharacter_projection r m u]
  rw [← axialL2Projection_inner,hs,inner_smul_left,Complex.conj_ofReal]
  unfold unsignedRowPair
  ring

private theorem adjacentPair_signed_im (r m : ℤ) (u v : CellL2) (s t : ℝ)
    (hs : axialL2Projection r v = (s:ℂ) • axialL2Projection r u)
    (ht : axialL2Projection m v = (t:ℂ) • axialL2Projection m u) :
    let c := (-3/40:ℂ)*shiftedAxialMomentum r*shiftedAxialMomentum m
    let z := unsignedRowPair r m u
    (inner ℂ v (adjacentPair r m u)).im = c.im*(s+t)*z.re+c.re*(s-t)*z.im := by
  dsimp only [adjacentPair]
  rw [add_apply,inner_add_right,restoredMeanHop_signed_pairing r m u v s hs,
    restoredMeanHop_signed_pairing m r u v t ht,unsignedRowPair_reverse]
  rw [show (-3/40:ℂ)*shiftedAxialMomentum m*shiftedAxialMomentum r =
      (-3/40:ℂ)*shiftedAxialMomentum r*shiftedAxialMomentum m by ring]
  simp only [Complex.add_im,Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.conj_re,Complex.conj_im]
  ring

/-- The restored negative and positive same-sign links each charge
3/40 of the two incident row masses. The center link charges 3/80. -/
theorem restoredMeanLinks_signed_im_lower (u v : CellL2)
    (hSign : ∀ r : ℤ, axialL2Projection r v =
      (halfShiftSign r:ℂ) • axialL2Projection r u) :
    -(3/40:ℝ)*(‖axialL2Projection (-2) u‖^2+‖axialL2Projection (-1) u‖^2)-
      (3/80:ℝ)*(‖axialL2Projection (-1) u‖^2+‖axialL2Projection 0 u‖^2)-
      (3/40:ℝ)*(‖axialL2Projection 0 u‖^2+‖axialL2Projection 1 u‖^2) ≤
      (inner ℂ v (restoredMeanLinks u)).im := by
  have hNeg := adjacentPair_signed_im (-2) (-1) u v _ _ (hSign (-2)) (hSign (-1))
  have hMid := adjacentPair_signed_im (-1) 0 u v _ _ (hSign (-1)) (hSign 0)
  have hPos := adjacentPair_signed_im 0 1 u v _ _ (hSign 0) (hSign 1)
  norm_num [halfShiftSign,shiftedAxialMomentum,Complex.mul_re,Complex.mul_im,Complex.add_re,
    Complex.add_im,Complex.div_re,Complex.div_im] at hNeg hMid hPos
  have hn := (Complex.abs_re_le_norm (unsignedRowPair (-2) (-1) u)).trans
    (unsignedRowPair_norm_le (-2) (-1) u)
  have hm := (Complex.abs_im_le_norm (unsignedRowPair (-1) 0 u)).trans
    (unsignedRowPair_norm_le (-1) 0 u)
  have hp := (Complex.abs_re_le_norm (unsignedRowPair 0 1 u)).trans
    (unsignedRowPair_norm_le 0 1 u)
  have hSplit : restoredMeanLinks = adjacentPair (-2) (-1)+adjacentPair (-1) 0+adjacentPair 0 1 := by
    unfold restoredMeanLinks adjacentPair
    abel
  rw [hSplit,add_apply,add_apply,inner_add_right,inner_add_right,Complex.add_im,Complex.add_im]
  linarith only [hNeg,hMid,hPos,(abs_le.mp hn).2,(abs_le.mp hm).2,(abs_le.mp hp).2]

end PeriodicAcoustic.Class56
