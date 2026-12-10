import PeriodicAcoustic.Class65MiddleAnnulusRows
import PeriodicAcoustic.Class65MiddleSignedRows

/-! A finite exterior section uses only a subset of the exact same-sign
Laurent row cap. The Fourier differences reindex without duplication. -/

open scoped BigOperators

namespace PeriodicAcoustic.Class65

open Class63 Class59

namespace MiddleWindowRow

theorem sameSignLaurentCap_nonneg (r : MiddleWindowRow) (F : Finset TransverseIndex)
    (m q : TransverseIndex) (i j : LiftRow) : 0 ≤ r.sameSignLaurentCap F m q i j := by
  unfold sameSignLaurentCap
  split
  · unfold gaussianCoefficientAbsBound
    positivity
  · exact le_rfl

theorem sameSignLaurentCap_eq_zero_outside (r : MiddleWindowRow) (F : Finset TransverseIndex)
    (m q : TransverseIndex) (i j : LiftRow) (hq : q ∉ liftFrequencyBox) :
    r.sameSignLaurentCap F m q i j = 0 := by
  simp [sameSignLaurentCap,rotatedLiftPotential_zero_outside q i j hq,gaussianCoefficientAbsBound]

theorem sum_sameSignLaurentCap_over_targets_le (r : MiddleWindowRow)
    (F T : Finset TransverseIndex) (m : TransverseIndex) (i j : LiftRow) :
    (∑ n ∈ T, r.sameSignLaurentCap F m (m-n) i j) ≤
      ∑ q ∈ liftFrequencyBox, r.sameSignLaurentCap F m q i j := by
  classical
  let U := T.filter fun n => m-n ∈ liftFrequencyBox
  have hRestrict :
      (∑ n ∈ U, r.sameSignLaurentCap F m (m-n) i j) =
        ∑ n ∈ T, r.sameSignLaurentCap F m (m-n) i j := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro n hn hNot
    have hq : m-n ∉ liftFrequencyBox := by
      simpa only [U,Finset.mem_filter,hn,true_and] using hNot
    exact r.sameSignLaurentCap_eq_zero_outside F m (m-n) i j hq
  have hInj : Set.InjOn (fun n : TransverseIndex => m-n) (↑U : Set TransverseIndex) := by
    intro p _ q _ h
    change m-p = m-q at h
    calc
      p = m-(m-p) := by abel
      _ = m-(m-q) := by rw [h]
      _ = q := by abel
  have hUnder : (U.image fun n => m-n) ⊆ liftFrequencyBox := by
    intro q hq
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hq
    exact (Finset.mem_filter.mp hn).2
  calc
    _ = ∑ n ∈ U, r.sameSignLaurentCap F m (m-n) i j := hRestrict.symm
    _ = ∑ q ∈ (U.image fun n => m-n), r.sameSignLaurentCap F m q i j :=
      by rw [Finset.sum_image hInj]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hUnder
      (fun q _ _ => r.sameSignLaurentCap_nonneg F m q i j)

end MiddleWindowRow
end PeriodicAcoustic.Class65
