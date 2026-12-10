import PeriodicAcoustic.R151CornerWitnesses

/-! Exact maximum of the first geometric plus zero at every integer cutoff. -/

namespace PeriodicAcoustic.Remark151

private theorem diagonal_first_positive (M a b : ℤ) (hM : 1 ≤ M) (hM' : M ≤ 10)
    (ht : 0 < a+b) (hw : geometricWord (M,M) (M,M-1) a b) :
    (if M ≤ 5 then 4*M-1 else 4*M-3) ≤ |a|+|b| := by
  have hw' : 10*|2*M*(a+b)-b| ≤ |b| := by
    simp only [geometricWord,charge,difference] at hw
    have hq : a*(M+M)+b*(M+(M-1)) = 2*M*(a+b)-b := by ring
    have hd : a*(M-M)+b*(M-(M-1)) = b := by ring
    simpa only [hq,hd] using hw.2
  have hq := le_abs_self (2*M*(a+b)-b)
  have hprod : 0 < M*(a+b) := mul_pos (by omega) ht
  have hb : 0 < b := by
    by_contra! hnb
    rw [abs_of_nonpos hnb] at hw'
    linarith
  rw [abs_of_pos hb] at hw'
  have hfactor := mul_le_mul_of_nonneg_right hM (show 0 ≤ a+b by omega)
  have ha : a ≤ 0 := by nlinarith only [hfactor,hw',hq,ht]
  rw [abs_of_nonpos ha, abs_of_pos hb]
  rcases eq_or_lt_of_le (show 1 ≤ a+b by omega) with h1|h2
  · have ht₁ : a+b = 1 := h1.symm
    rw [ht₁,mul_one] at hw' hq
    split <;> omega
  · have hl := mul_le_mul_of_nonneg_left (show 2 ≤ a+b by omega) (show 0 ≤ 40*M-11 by omega)
    have hlarge : 4*M-1 ≤ -a+b := by linarith only [hw',hq,hl,hM]
    split <;> omega

theorem diagonal_first_geometric_word (M : ℤ) (hM : 1 ≤ M) (hM' : M ≤ 10) :
    geometricWordWithin (M,M) (M,M-1) (if M ≤ 5 then 4*M-1 else 4*M-3) ∧
    ∀ a b : ℤ, geometricWord (M,M) (M,M-1) a b →
      (if M ≤ 5 then 4*M-1 else 4*M-3) ≤ |a|+|b| := by
  constructor
  · by_cases h5 : M ≤ 5
    · simp only [ite_eq_left h5]
      refine ⟨1-2*M,2*M,⟨Or.inr (by omega),?_⟩,?_⟩
      · unfold charge difference
        dsimp only
        rw [show (1-2*M)*(M+M)+2*M*(M+(M-1)) = 0 by ring,abs_zero,mul_zero]
        exact abs_nonneg _
      · rw [abs_of_nonpos (by omega : 1-2*M ≤ 0),abs_of_nonneg (by omega : 0 ≤ 2*M)]
        omega
    · simp only [ite_eq_right h5]
      refine ⟨2-2*M,2*M-1,⟨Or.inr (by omega),?_⟩,?_⟩
      · unfold charge difference
        dsimp only
        rw [show (2-2*M)*(M+M)+(2*M-1)*(M+(M-1)) = 1 by ring,
          show (2-2*M)*(M-M)+(2*M-1)*(M-(M-1)) = 2*M-1 by ring,
          abs_one,abs_of_nonneg (by omega : 0 ≤ 2*M-1)]
        omega
      · rw [abs_of_nonpos (by omega : 2-2*M ≤ 0),abs_of_nonneg (by omega : 0 ≤ 2*M-1)]
        omega
  · intro a b hw
    rcases lt_trichotomy (a+b) 0 with ht|ht|ht
    · have hwn : geometricWord (M,M) (M,M-1) (-a) (-b) := by
        refine ⟨by have := hw.1; omega,?_⟩
        rw [neg_mul,neg_mul,neg_mul,neg_mul, ← neg_add, ← neg_add, abs_neg, abs_neg]
        exact hw.2
      simpa only [abs_neg] using diagonal_first_positive M (-a) (-b) hM hM' (by omega) hwn
    · exfalso
      have ha : a = -b := by omega
      have hq : a*charge (M,M)+b*charge (M,M-1) = -b := by rw [ha]; unfold charge; dsimp; ring
      have hd : a*difference (M,M)+b*difference (M,M-1) = b := by unfold difference; dsimp; ring
      have hb := hw.2
      rw [hq,hd,abs_neg] at hb
      have hz : |b| = 0 := by have := abs_nonneg b; omega
      have := abs_eq_zero.mp hz
      exact hw.1.elim (fun h => h (by omega)) (fun h => h this)
    · exact diagonal_first_positive M a b hM hM' ht hw

def extremalFirstWordLength (M : ℤ) : ℤ :=
  if M ≤ 5 then 4*M-1 else if M ≤ 10 then 4*M-3 else 4*M-4

theorem upper_extremal_first_word_length {M : ℤ} (hM : 1 ≤ M) {m n : Label}
    (hm : boundedLabel M m) (hn : boundedLabel M n) (h : labelDet m n ≠ 0) :
    geometricWordWithin m n (extremalFirstWordLength M) := by
  unfold extremalFirstWordLength
  split
  · exact geometricWordWithin_crude hM hm hn h
  split
  · exact geometricWordWithin_middle (by omega) hm hn h
  · exact geometricWordWithin_late (by omega) hm hn h

theorem lower_extremal_first_word_length (M : ℤ) (hM : 1 ≤ M) :
    ∃ m n : Label, boundedLabel M m ∧ boundedLabel M n ∧ labelDet m n ≠ 0 ∧
      geometricWordWithin m n (extremalFirstWordLength M) ∧
      ∀ a b : ℤ, geometricWord m n a b → extremalFirstWordLength M ≤ |a|+|b| := by
  by_cases h10 : M ≤ 10
  · have he : extremalFirstWordLength M = (if M ≤ 5 then 4*M-1 else 4*M-3) := by
      simp only [extremalFirstWordLength,ite_eq_left h10]
    have h := diagonal_first_geometric_word M hM h10
    refine ⟨(M,M),(M,M-1),?_,?_,?_,he ▸ h.1,?_⟩
    · unfold boundedLabel; dsimp; rw [abs_of_nonneg (by omega : 0 ≤ M)]; exact ⟨le_rfl,le_rfl⟩
    · unfold boundedLabel; dsimp; rw [abs_of_nonneg (by omega : 0 ≤ M),abs_of_nonneg (by omega : 0 ≤ M-1)]; omega
    · unfold labelDet; dsimp; ring_nf; omega
    · rw [he]; exact h.2
  · have he : extremalFirstWordLength M = 4*M-4 := by
      simp only [extremalFirstWordLength,ite_eq_right h10,ite_eq_right (show ¬ M ≤ 5 by omega)]
    have h := unimodular_first_geometric_word M (by omega)
    refine ⟨(M,M-1),(M-1,M-2),?_,?_,?_,he ▸ h.1,?_⟩
    · unfold boundedLabel; dsimp; rw [abs_of_nonneg (by omega : 0 ≤ M),abs_of_nonneg (by omega : 0 ≤ M-1)]; omega
    · unfold boundedLabel; dsimp; rw [abs_of_nonneg (by omega : 0 ≤ M-1),abs_of_nonneg (by omega : 0 ≤ M-2)]; omega
    · unfold labelDet; dsimp; ring_nf; omega
    · rw [he]; exact h.2


end PeriodicAcoustic.Remark151
