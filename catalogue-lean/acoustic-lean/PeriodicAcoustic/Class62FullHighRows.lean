import PeriodicAcoustic.Class62FastLocalArithmetic
import PeriodicAcoustic.Class62GlobalHighSymmetry

/-! Exact row regrouping of the symmetric whole-lattice high matrix. -/

open scoped BigOperators

namespace PeriodicAcoustic.Class62

def localHighKeySet (p : DetuningRow) : Finset HorizontalLaurentKey :=
  (localHighKeys p).toFinset

theorem mem_localHighKeySet_iff (p : DetuningRow) (k : HorizontalLaurentKey) :
    k ∈ localHighKeySet p ↔ k.1 = p ∧ ∃ s r, highSlotKey s r = k := by
  simpa only [localHighKeySet,List.mem_toFinset] using mem_localHighKeys_iff p k

theorem fullHighCoefficient_zero_off_local_keys (strip : ℕ) (k : HorizontalLaurentKey)
    (hk : k ∉ localHighKeySet k.1) : fullHighCoefficient strip k = 0 := by
  rw [← localHighCoefficient_eq_full]
  apply localHighCoefficient_zero_off_keys
  simpa only [localHighKeySet,List.mem_toFinset] using hk

theorem fullHighEntry_row_eq_key_sum (strip : ℕ) (w : DetuningRow → ℝ) (p : DetuningRow) :
    (∑' q, fullHighEntry strip p q*w q) =
      ∑ k ∈ localHighKeySet p, ‖GaussianRat.toComplex (fullHighCoefficient strip k)‖*w k.2.1 := by
  classical
  let K := localHighKeySet p
  let f (k : HorizontalLaurentKey) := ‖GaussianRat.toComplex (fullHighCoefficient strip k)‖*w k.2.1
  let M := K.image fun k => k.2.1
  have ht (q : DetuningRow) :
      fullHighEntry strip p q*w q = ∑ k ∈ K.filter (fun k => k.2.1 = q), f k := by
    let F := K.filter fun k => k.2.1 = q
    let H := F.image fun k => k.2.2
    have hOutside (h : ℤ) (hh : h ∉ H) : f (p,q,h) = 0 := by
      have hOff : (p,q,h) ∉ K := fun hK => hh
        (Finset.mem_image.mpr ⟨(p,q,h),Finset.mem_filter.mpr ⟨hK,rfl⟩,rfl⟩)
      dsimp only [f]
      rw [fullHighCoefficient_zero_off_local_keys strip (p,q,h) hOff,map_zero,norm_zero,zero_mul]
    unfold fullHighEntry
    rw [← tsum_mul_right]
    change (∑' h : ℤ, f (p,q,h)) = _
    rw [tsum_eq_sum hOutside]
    unfold H
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro k hk
      obtain ⟨hK,hq⟩ := Finset.mem_filter.mp hk
      have hp := ((mem_localHighKeySet_iff p k).mp hK).1
      rw [show (p,q,k.2.2) = k from Prod.ext hp.symm (Prod.ext hq.symm rfl)]
    · intro k hk l hl he
      obtain ⟨hK,hq⟩ := Finset.mem_filter.mp hk
      obtain ⟨hL,hlq⟩ := Finset.mem_filter.mp hl
      have hp := ((mem_localHighKeySet_iff p k).mp hK).1
      have hlp := ((mem_localHighKeySet_iff p l).mp hL).1
      exact Prod.ext (hp.trans hlp.symm) (Prod.ext (hq.trans hlq.symm) he)
  have hOut (q : DetuningRow) (hq : q ∉ M) : fullHighEntry strip p q*w q = 0 := by
    rw [ht, Finset.sum_eq_zero]
    intro k hk
    exact (hq (Finset.mem_image.mpr ⟨k,(Finset.mem_filter.mp hk).1,
      (Finset.mem_filter.mp hk).2⟩)).elim
  rw [tsum_eq_sum hOut]
  simp_rw [ht]
  exact Finset.sum_fiberwise_of_maps_to (fun k hk => Finset.mem_image_of_mem _ hk) f

theorem fullHighEntry_row_le_roundedKeys (strip : ℕ) (x : DetuningRow → ℕ) (p : DetuningRow) :
    (∑' q, fullHighEntry strip p q*(x q : ℝ)) ≤
      ((∑ k ∈ localHighKeySet p, sharpenedRoundedModulus (localHighCoefficient strip k)*x k.2.1 : ℕ) : ℝ)/100000000 := by
  rw [fullHighEntry_row_eq_key_sum]
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro k _
  rw [localHighCoefficient_eq_full, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (sharpenedRoundedModulus_dominates _)
    (Nat.cast_nonneg _)

end PeriodicAcoustic.Class62

