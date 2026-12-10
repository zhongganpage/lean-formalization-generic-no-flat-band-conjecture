import PeriodicAcoustic.Class69LiouvilleWeakSeparation

/-! The first partial pencil is symmetric for the variable mass inner
product after restriction to the sum kernel. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped InnerProductSpace ContDiff

namespace PeriodicAcoustic.Class69

open Class35 Class37 Class43 Class49

attribute [local instance] circleHaarMeasureSpace

private theorem separatedTransversePartialPencil_smooth_mul_comm (i : Fin 2)
    (W V : C(TransverseCell,ℝ)) (hV : SmoothPeriodicScalar (fun x => (V (transversePoint x):ℂ)))
    (hZero : scalarMomentum i.succ (fun x => (V (transversePoint x):ℂ)) = 0)
    (f : transverseKineticDomain) :
    separatedTransversePartialPencil i W ⟨transversePotential V V.continuous f.val,
      transversePotential_smooth_preservesKineticDomain V hV f⟩ =
        transversePotential V V.continuous (separatedTransversePartialPencil i W f) := by
  rw [separatedTransversePartialPencil_apply,separatedTransversePartialPencil_apply,
    transversePartialKinetic_smooth_mul_comm i V hV hZero,map_add]
  rw [transversePotential_commute W V f.val]

namespace LiouvilleProfiles

variable (p : LiouvilleProfiles)

theorem shiftedFirst_smooth (E energy : ℝ)
    (hu : ContDiff ℝ ∞ (fun x : ℝ => (p.u x:ℂ)))
    (hw : ContDiff ℝ ∞ (fun x : ℝ => (p.w₁ x:ℂ))) :
    ContDiff ℝ ∞ (fun x : ℝ => (p.shiftedFirst E energy x:ℂ)) := by
  simp only [shiftedFirst,ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul,
    Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_neg]
  exact (contDiff_const.mul hw).sub (contDiff_const.mul hu)

theorem shiftedSecond_smooth (E energy : ℝ)
    (hv : ContDiff ℝ ∞ (fun x : ℝ => (p.v x:ℂ)))
    (hw : ContDiff ℝ ∞ (fun x : ℝ => (p.w₂ x:ℂ))) :
    ContDiff ℝ ∞ (fun x : ℝ => (p.shiftedSecond E energy x:ℂ)) := by
  simp only [shiftedSecond,ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul,
    Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_neg]
  exact (contDiff_const.mul hw).sub (contDiff_const.mul hv)

theorem partialPencil_weighted_symmetry (E energy : ℝ)
    (hu : ContDiff ℝ ∞ (fun x : ℝ => (p.u x:ℂ))) (hv : ContDiff ℝ ∞ (fun x : ℝ => (p.v x:ℂ)))
    (f g : transverseKineticDomain) :
    let A := separatedTransversePartialPencil 0 (transverseCoordinatePotential 0 (p.shiftedFirst E energy))
    let B := separatedTransversePartialPencil 1 (transverseCoordinatePotential 1 (p.shiftedSecond E energy))
    A f+B f = 0 → A g+B g = 0 →
      transverseWeightedPair p.mass (A f) g.val = transverseWeightedPair p.mass f.val (A g) := by
  let A := separatedTransversePartialPencil 0 (transverseCoordinatePotential 0 (p.shiftedFirst E energy))
  let B := separatedTransversePartialPencil 1 (transverseCoordinatePotential 1 (p.shiftedSecond E energy))
  let U := transverseCoordinatePotential 0 p.u
  let V := transverseCoordinatePotential 1 p.v
  let M := (transversePotential U U.continuous).toLinearMap
  let N := (transversePotential V V.continuous).toLinearMap
  have hU := transverseCoordinatePotential_smooth 0 p.u hu
  have hV := transverseCoordinatePotential_smooth 1 p.v hv
  let M' := (M.comp transverseKineticDomain.subtype).codRestrict transverseKineticDomain
    (transversePotential_smooth_preservesKineticDomain U hU)
  let N' := (N.comp transverseKineticDomain.subtype).codRestrict transverseKineticDomain
    (transversePotential_smooth_preservesKineticDomain V hV)
  change A f+B f = 0 → A g+B g = 0 →
    transverseWeightedPair p.mass (A f) g.val = transverseWeightedPair p.mass f.val (A g)
  intro hf hg
  have h₁ (z : transverseKineticDomain) : N (A z) = A (N' z) :=
    (separatedTransversePartialPencil_smooth_mul_comm 0 _ V hV
      (transverseCoordinatePotential_off_momentum 0 1 (by decide) p.v) z).symm
  have h₀ (z : transverseKineticDomain) : M (B z) = B (M' z) :=
    (separatedTransversePartialPencil_smooth_mul_comm 1 _ U hU
      (transverseCoordinatePotential_off_momentum 1 0 (by decide) p.u) z).symm
  have hI := weighted_symmetric_on_sum_kernel transverseKineticDomain A B M N M' N'
    (fun _ => rfl) (fun _ => rfl) (transversePotential_isSymmetric U U.continuous)
    (transversePotential_isSymmetric V V.continuous)
    (separatedTransversePartialPencil_symmetric 0 _) (separatedTransversePartialPencil_symmetric 1 _)
    h₁ h₀ f g hf hg
  have hM (z : TransverseL2) : (M+N) z = transversePotential p.mass p.mass.continuous z := by
    change transversePotentialLinear U z+transversePotentialLinear V z = transversePotentialLinear p.mass z
    rw [← add_apply,← map_add]
    rfl
  rw [hM,hM] at hI
  rw [← inner_transversePotential_weightedPair,← inner_transversePotential_weightedPair]
  exact ((transversePotential_isSymmetric p.mass p.mass.continuous) (A f) g.val).symm.trans hI

end LiouvilleProfiles

end PeriodicAcoustic.Class69

