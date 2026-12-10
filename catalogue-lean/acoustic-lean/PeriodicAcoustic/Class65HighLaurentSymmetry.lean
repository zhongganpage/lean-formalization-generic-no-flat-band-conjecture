import PeriodicAcoustic.Class65GlobalPhysicalLaurent

/-! Adjoint symmetry of the full unrounded Class 65 Laurent coefficients
and of the resulting rounded high comparison. -/

noncomputable section

open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class65

open Class62

def adjointLaurentKey (k : HorizontalLaurentKey) : HorizontalLaurentKey :=
  (k.2.1,k.1,-k.2.2)

theorem adjointLaurentKey_involutive : Function.Involutive adjointLaurentKey := by
  rintro ⟨i,j,h⟩
  simp [adjointLaurentKey]

def adjointHighLaurentSlot : HighLaurentSlot ≃ HighLaurentSlot where
  toFun i := (i.1,!i.2.1,!i.2.2.1,i.2.2.2)
  invFun i := (i.1,!i.2.1,!i.2.2.1,i.2.2.2)
  left_inv := by rintro ⟨n,s,b,a⟩; simp
  right_inv := by rintro ⟨n,s,b,a⟩; simp

theorem highLaurentSlotKey_adjoint (i : HighLaurentSlot) (r : ℤ) :
    highLaurentSlotKey (adjointHighLaurentSlot i) r = adjointLaurentKey (highLaurentSlotKey i r) := by
  obtain ⟨n,s,b,a⟩ := i
  cases s <;> cases b <;>
    simp [adjointHighLaurentSlot, highLaurentSlotKey, slotEndpoints, adjointLaurentKey]

theorem sharpenedRoundedModulus_star (z : GaussianRat) :
    sharpenedRoundedModulus (star z) = sharpenedRoundedModulus z := by
  have h : ‖GaussianRat.toComplex (star z)‖ = ‖GaussianRat.toComplex z‖ := by
    rw [GaussianRat.toComplex_star, Complex.norm_conj]
  exact le_antisymm
    ((sharpenedRoundedModulus_le_iff _ _).mpr (h.trans_le (sharpenedRoundedModulus_dominates z)))
    ((sharpenedRoundedModulus_le_iff _ _).mpr (h.symm.trans_le (sharpenedRoundedModulus_dominates (star z))))

namespace DetuningRegime

theorem highLaurentSlotCoefficient_adjoint (p : DetuningRegime) (i : HighLaurentSlot) (r : ℤ) :
    p.highLaurentSlotCoefficient (adjointHighLaurentSlot i) r =
      star (p.highLaurentSlotCoefficient i r) := by
  obtain ⟨n,s,b,a⟩ := i
  cases s <;> cases b <;>
    simp [adjointHighLaurentSlot, highLaurentSlotCoefficient, slotEndpoints, star_mul]

theorem fullHighLaurentCoefficient_adjoint (p : DetuningRegime) (k : HorizontalLaurentKey) :
    p.fullHighLaurentCoefficient (adjointLaurentKey k) = star (p.fullHighLaurentCoefficient k) := by
  classical
  let : DecidableEq HorizontalLaurentKey := Classical.decEq _
  unfold fullHighLaurentCoefficient combinedVerticalCoefficient
  rw [star_sum]
  conv_lhs => rw [← Equiv.sum_comp adjointHighLaurentSlot]
  apply Finset.sum_congr rfl
  intro i _
  let r := k.1.2-(highLaurentSlotKey i 0).1.2
  let s := (adjointLaurentKey k).1.2-(highLaurentSlotKey (adjointHighLaurentSlot i) 0).1.2
  have h (r s : ℤ) (hr : highLaurentSlotKey i r = k)
      (hs : highLaurentSlotKey (adjointHighLaurentSlot i) s = adjointLaurentKey k) : s = r := by
    rw [highLaurentSlotKey_adjoint, adjointLaurentKey_involutive.injective.eq_iff] at hs
    have hR := highLaurentSlotKey_outputVert i r
    have hS := highLaurentSlotKey_outputVert i s
    rw [hr] at hR
    rw [hs] at hS
    omega
  change (if highLaurentSlotKey (adjointHighLaurentSlot i) s = adjointLaurentKey k then
      p.highLaurentSlotCoefficient (adjointHighLaurentSlot i) s else 0) =
    star (if highLaurentSlotKey i r = k then p.highLaurentSlotCoefficient i r else 0)
  by_cases hr : highLaurentSlotKey i r = k
  · have hs' : highLaurentSlotKey (adjointHighLaurentSlot i) s = adjointLaurentKey k := by
      have hVert := congrArg (fun v : HorizontalLaurentKey => (adjointLaurentKey v).1.2) hr
      change (adjointLaurentKey (highLaurentSlotKey i r)).1.2 = (adjointLaurentKey k).1.2 at hVert
      rw [← highLaurentSlotKey_adjoint, highLaurentSlotKey_outputVert] at hVert
      have he : s = r := by dsimp [s]; omega
      rw [he, highLaurentSlotKey_adjoint, hr]
    rw [ite_eq_left hs', ite_eq_left hr, h r s hr hs', p.highLaurentSlotCoefficient_adjoint]
  · have hs' : highLaurentSlotKey (adjointHighLaurentSlot i) s ≠ adjointLaurentKey k := by
      intro hs
      rw [highLaurentSlotKey_adjoint, adjointLaurentKey_involutive.injective.eq_iff] at hs
      have hVert := highLaurentSlotKey_outputVert i s
      rw [hs] at hVert
      have he : s = r := by dsimp [r]; omega
      exact hr (he ▸ hs)
    rw [ite_eq_right hs', ite_eq_right hr, star_zero]

/-- The two transposed global row entries have identical rounded
Laurent weights after reversing the horizontal frequency. -/
theorem roundedHighCoefficient_adjoint (p : DetuningRegime) (k : HorizontalLaurentKey) :
    sharpenedRoundedModulus (p.fullHighLaurentCoefficient (adjointLaurentKey k)) =
      sharpenedRoundedModulus (p.fullHighLaurentCoefficient k) := by
  rw [p.fullHighLaurentCoefficient_adjoint, sharpenedRoundedModulus_star]

end DetuningRegime
end PeriodicAcoustic.Class65
