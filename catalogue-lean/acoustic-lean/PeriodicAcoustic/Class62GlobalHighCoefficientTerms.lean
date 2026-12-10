import PeriodicAcoustic.Class62GlobalPhysicalLaurent

/-! The finite slot expression of the infinite-lattice coefficient. -/

noncomputable section

open scoped BigOperators

namespace PeriodicAcoustic.Class62

/-- The one possible contribution of a finite slot to a prescribed key. -/
noncomputable def highSlotContribution (strip : ℕ) (k : HorizontalLaurentKey)
    (s : HighLaurentSlot) : GaussianRat :=
  let r := k.1.2-(highSlotKey s 0).1.2
  @ite GaussianRat (highSlotKey s r = k) (Classical.propDecidable _)
    (highSlotCoefficient strip s r) 0

theorem fullHighCoefficient_eq_slot_sum (strip : ℕ) (k : HorizontalLaurentKey) :
    fullHighCoefficient strip k = ∑ s, highSlotContribution strip k s := rfl

end PeriodicAcoustic.Class62

