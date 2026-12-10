import PeriodicAcoustic.R151SmallFrequencyExtremizers

/-! Exact extremum for arbitrary symmetric rank-two supports, interpreted as lists of shifts. -/

namespace PeriodicAcoustic.Remark151

def symmetricSupport (S : Set Label) : Prop := ∀ m ∈ S, -m ∈ S

def supportHasRankTwo (S : Set Label) : Prop := ∃ m ∈ S, ∃ n ∈ S, labelDet m n ≠ 0

def supportWord (S : Set Label) (L : List Label) : Prop := ∀ p ∈ L, p ∈ S

private def signedCopies (m : Label) (a : ℤ) : List Label :=
  List.replicate a.natAbs (if 0 ≤ a then m else -m)

private theorem signedCopies_sum (m : Label) (a : ℤ) : (signedCopies m a).sum = a • m := by
  unfold signedCopies
  rw [List.sum_replicate]
  by_cases ha : 0 ≤ a
  · rw [ite_eq_left ha, ← natCast_zsmul, Int.natCast_natAbs, abs_of_nonneg ha]
  · rw [ite_eq_right ha, ← natCast_zsmul, zsmul_neg, Int.natCast_natAbs, abs_of_nonpos (by omega), neg_zsmul, neg_neg]

private theorem signedCopies_support {S : Set Label} (hS : symmetricSupport S) {m : Label}
    (hm : m ∈ S) (a : ℤ) : supportWord S (signedCopies m a) := by
  intro p hp
  have he := List.eq_of_mem_replicate hp
  rw [he]
  split
  · exact hm
  · exact hS m hm

theorem upper_first_word_full_support {M : ℤ} (hM : 1 ≤ M) (S : Set Label)
    (hbound : ∀ m ∈ S, boundedLabel M m) (hSymm : symmetricSupport S) (hRank : supportHasRankTwo S) :
    ∃ L : List Label, supportWord S L ∧ plusZero L.sum.1 L.sum.2 ∧
      (L.length : ℤ) ≤ extremalFirstWordLength M := by
  obtain ⟨m,hm,n,hn,h⟩ := hRank
  obtain ⟨a,b,hw,hcost⟩ := upper_extremal_first_word_length hM (hbound m hm) (hbound n hn) h
  refine ⟨signedCopies m a ++ signedCopies n b,?_⟩
  constructor
  · intro p hp
    rcases List.mem_append.mp hp with hpm|hpn
    · exact signedCopies_support hSymm hm a p hpm
    · exact signedCopies_support hSymm hn b p hpn
  constructor
  · rw [List.sum_append,signedCopies_sum,signedCopies_sum]
    change plusZero (a*m.1+b*n.1) (a*m.2+b*n.2)
    exact (geometricWord_iff_plusZero m n h a b).mp hw
  · simpa only [List.length_append,signedCopies,List.length_replicate,Int.natCast_add,Int.natCast_natAbs] using hcost

private def generatedPair (m n : Label) : Set Label := {p | p = m ∨ p = n ∨ p = -m ∨ p = -n}

private theorem pair_word_coefficients (m n : Label) (L : List Label) (h : supportWord (generatedPair m n) L) :
    ∃ a b : ℤ, L.sum = a • m + b • n ∧ |a|+|b| ≤ (L.length : ℤ) := by
  induction L with
  | nil => exact ⟨0,0,by simp⟩
  | cons p L ih =>
    have htail : supportWord (generatedPair m n) L := fun p hp => h p (List.mem_cons_of_mem _ hp)
    obtain ⟨a,b,hs,hcost⟩ := ih htail
    have hp : p = m ∨ p = n ∨ p = -m ∨ p = -n := h p (List.mem_cons_self ..)
    have hcost₁ : |a+1|+|b| ≤ ((p::L).length : ℤ) := by
      have hu := abs_add_le a (1 : ℤ)
      simp only [abs_one] at hu
      simpa only [List.length_cons,Int.natCast_succ] using (show |a+1|+|b| ≤ (L.length : ℤ)+1 by omega)
    have hcost₂ : |a|+|b+1| ≤ ((p::L).length : ℤ) := by
      have hu := abs_add_le b (1 : ℤ)
      simp only [abs_one] at hu
      simpa only [List.length_cons,Int.natCast_succ] using (show |a|+|b+1| ≤ (L.length : ℤ)+1 by omega)
    have hcost₃ : |a-1|+|b| ≤ ((p::L).length : ℤ) := by
      have hu := abs_add_le a (-1 : ℤ)
      simp only [abs_neg,abs_one, ← sub_eq_add_neg] at hu
      simpa only [List.length_cons,Int.natCast_succ] using (show |a-1|+|b| ≤ (L.length : ℤ)+1 by omega)
    have hcost₄ : |a|+|b-1| ≤ ((p::L).length : ℤ) := by
      have hu := abs_add_le b (-1 : ℤ)
      simp only [abs_neg,abs_one, ← sub_eq_add_neg] at hu
      simpa only [List.length_cons,Int.natCast_succ] using (show |a|+|b-1| ≤ (L.length : ℤ)+1 by omega)
    rcases hp with rfl|rfl|rfl|rfl
    · exact ⟨a+1,b,by rw [List.sum_cons,hs,add_zsmul,one_zsmul]; abel,hcost₁⟩
    · exact ⟨a,b+1,by rw [List.sum_cons,hs,add_zsmul,one_zsmul]; abel,hcost₂⟩
    · exact ⟨a-1,b,by rw [List.sum_cons,hs,sub_zsmul,one_zsmul]; abel,hcost₃⟩
    · exact ⟨a,b-1,by rw [List.sum_cons,hs,sub_zsmul,one_zsmul]; abel,hcost₄⟩

theorem lower_first_word_full_support (M : ℤ) (hM : 1 ≤ M) :
    ∃ S : Set Label, (∀ m ∈ S, boundedLabel M m) ∧ symmetricSupport S ∧ supportHasRankTwo S ∧
      ∀ L : List Label, supportWord S L → plusZero L.sum.1 L.sum.2 →
        extremalFirstWordLength M ≤ (L.length : ℤ) := by
  obtain ⟨m,n,hm,hn,h,_,hl⟩ := lower_extremal_first_word_length M hM
  refine ⟨generatedPair m n,?_,?_,⟨m,Or.inl rfl,n,Or.inr (Or.inl rfl),h⟩,?_⟩
  · intro p hp
    have hflip (q : Label) (hq : boundedLabel M q) : boundedLabel M (-q) := by
      simpa only [boundedLabel,Prod.fst_neg,Prod.snd_neg,abs_neg] using hq
    rcases hp with rfl|rfl|rfl|rfl
    · exact hm
    · exact hn
    · exact hflip m hm
    · exact hflip n hn
  · intro p hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inl (neg_neg m)
    · exact Or.inr (Or.inl (neg_neg n))
  · intro L hL hZ
    obtain ⟨a,b,hs,hcost⟩ := pair_word_coefficients m n L hL
    rw [hs] at hZ
    change plusZero (a*m.1+b*n.1) (a*m.2+b*n.2) at hZ
    exact (hl a b ((geometricWord_iff_plusZero m n h a b).mpr hZ)).trans hcost


end PeriodicAcoustic.Remark151
