import PeriodicAcoustic.R151ResonanceLengths

/-! Geometric zeros for rank-two symmetric angular supports. -/

namespace PeriodicAcoustic.Remark151

abbrev Label := ℤ × ℤ

def charge (m : Label) : ℤ := m.1 + m.2
def difference (m : Label) : ℤ := m.1 - m.2
def labelDet (m n : Label) : ℤ := m.1*n.2-m.2*n.1
def boundedLabel (M : ℤ) (m : Label) : Prop := |m.1| ≤ M ∧ |m.2| ≤ M

def geometricWord (m n : Label) (a b : ℤ) : Prop :=
  (a ≠ 0 ∨ b ≠ 0) ∧ 10*|a*charge m+b*charge n| ≤ |a*difference m+b*difference n|

def geometricWordWithin (m n : Label) (B : ℤ) : Prop :=
  ∃ a b : ℤ, geometricWord m n a b ∧ |a|+|b| ≤ B

theorem geometricWord_iff_plusZero (m n : Label) (h : labelDet m n ≠ 0) (a b : ℤ) :
    geometricWord m n a b ↔ plusZero (a*m.1+b*n.1) (a*m.2+b*n.2) := by
  have hq : a*charge m+b*charge n = (a*m.1+b*n.1)+(a*m.2+b*n.2) := by unfold charge; ring
  have hd : a*difference m+b*difference n = (a*m.1+b*n.1)-(a*m.2+b*n.2) := by unfold difference; ring
  unfold geometricWord plusZero
  rw [hq,hd]
  apply and_congr_left
  intro _
  constructor
  · intro hcoeff
    by_contra! hn
    have ha : a * labelDet m n = 0 := by
      unfold labelDet
      linear_combination n.2 * hn.1 - n.1 * hn.2
    have hb : b * labelDet m n = 0 := by
      unfold labelDet
      linear_combination m.1 * hn.2 - m.2 * hn.1
    rcases hcoeff with ha'|hb'
    · exact (mul_ne_zero ha' h) ha
    · exact (mul_ne_zero hb' h) hb
  · intro hlabel
    by_contra! hn
    simp [hn.1,hn.2] at hlabel

theorem geometricWordWithin_mono {m n : Label} {B C : ℤ}
    (h : geometricWordWithin m n B) (hBC : B ≤ C) : geometricWordWithin m n C := by
  obtain ⟨a,b,hw,hB⟩ := h
  exact ⟨a,b,hw,hB.trans hBC⟩

theorem geometricWordWithin_swap (m n : Label) (B : ℤ) :
    geometricWordWithin m n B ↔ geometricWordWithin n m B := by
  suffices h : ∀ m n, geometricWordWithin m n B → geometricWordWithin n m B from ⟨h m n, h n m⟩
  rintro m n ⟨a,b,⟨hn,hw⟩,hB⟩
  exact ⟨b,a,⟨hn.symm,by simpa only [add_comm] using hw⟩, by simpa only [add_comm] using hB⟩

theorem geometricWordWithin_flipLeft (m n : Label) (B : ℤ) :
    geometricWordWithin (-m.1,-m.2) n B ↔ geometricWordWithin m n B := by
  unfold geometricWordWithin geometricWord charge difference
  constructor
  · rintro ⟨a,b,⟨h,hw⟩,hB⟩
    refine ⟨-a,b,⟨by omega,?_⟩,by simpa only [abs_neg] using hB⟩
    rw [show -a*(m.1+m.2) = a*(-m.1 + -m.2) by ring,
      show -a*(m.1-m.2) = a*(-m.1 - -m.2) by ring]
    exact hw
  · rintro ⟨a,b,⟨h,hw⟩,hB⟩
    refine ⟨-a,b,⟨by omega,?_⟩,by simpa only [abs_neg] using hB⟩
    change 10*|(-a)*(-m.1 + -m.2)+b*(n.1+n.2)| ≤ |(-a)*(-m.1 - -m.2)+b*(n.1-n.2)|
    rw [show -a*(-m.1 + -m.2) = a*(m.1+m.2) by ring,
      show -a*(-m.1 - -m.2) = a*(m.1-m.2) by ring]
    exact hw

theorem geometricWordWithin_flipRight (m n : Label) (B : ℤ) :
    geometricWordWithin m (-n.1,-n.2) B ↔ geometricWordWithin m n B := by
  rw [geometricWordWithin_swap m, geometricWordWithin_flipLeft, geometricWordWithin_swap n]

theorem label_charge_abs_le {M : ℤ} {m : Label} (hm : boundedLabel M m) : |charge m| ≤ 2*M := by
  unfold boundedLabel at hm
  unfold charge
  obtain ⟨hl,hu⟩ := abs_le.mp hm.1
  obtain ⟨hl',hu'⟩ := abs_le.mp hm.2
  exact abs_le.mpr (by omega)

theorem geometricWordWithin_charge_bound (m n : Label) :
    geometricWordWithin m n (max 1 (|charge m|+|charge n|)) := by
  by_cases hm : charge m = 0
  · exact ⟨1,0,⟨Or.inl one_ne_zero,by simp [hm]⟩,by simp⟩
  refine ⟨charge n,-charge m,⟨Or.inr (neg_ne_zero.mpr hm),?_⟩,?_⟩
  · rw [show charge n*charge m + -charge m*charge n = 0 by ring, abs_zero, mul_zero]
    exact abs_nonneg _
  · rw [abs_neg, add_comm]
    exact le_max_right _ _

theorem geometricWordWithin_crude {M : ℤ} (hM : 1 ≤ M) {m n : Label}
    (hm : boundedLabel M m) (hn : boundedLabel M n) (h : labelDet m n ≠ 0) :
    geometricWordWithin m n (4*M-1) := by
  apply geometricWordWithin_mono (geometricWordWithin_charge_bound m n)
  apply max_le
  · omega
  · have hq := label_charge_abs_le hm
    have hq' := label_charge_abs_le hn
    by_contra! hlt
    have hm' : |charge m| = 2*M := by omega
    have hn' : |charge n| = 2*M := by omega
    have corner (p : Label) (hp : boundedLabel M p) (hq : |charge p| = 2*M) : p.1 = p.2 := by
      obtain ⟨hL,hU⟩ := abs_le.mp hp.1
      obtain ⟨hL',hU'⟩ := abs_le.mp hp.2
      unfold charge at hq
      rcases le_or_gt 0 (p.1+p.2) with hz|hz
      · rw [abs_of_nonneg hz] at hq; omega
      · rw [abs_of_neg hz] at hq; omega
    apply h
    unfold labelDet
    rw [corner m hm hm', corner n hn hn', sub_self]

/-- The unimodular example attains the geometric lower bound for every `M ≥ 2`. -/
theorem unimodular_first_geometric_word (M : ℤ) (hM : 2 ≤ M) :
    geometricWordWithin (M,M-1) (M-1,M-2) (4*M-4) ∧
    ∀ a b : ℤ, geometricWord (M,M-1) (M-1,M-2) a b → 4*M-4 ≤ |a|+|b| := by
  have hdet : labelDet (M,M-1) (M-1,M-2) ≠ 0 := by
    have : labelDet (M,M-1) (M-1,M-2) = -1 := by unfold labelDet; dsimp; ring
    omega
  constructor
  · refine ⟨2*M-3,-(2*M-1),?_⟩
    constructor
    · apply (geometricWord_iff_plusZero _ _ hdet _ _).mpr
      have hx : (2*M-3)*M + -(2*M-1)*(M-1) = -1 := by ring
      have hz : (2*M-3)*(M-1) + -(2*M-1)*(M-2) = 1 := by ring
      dsimp only
      rw [hx,hz]
      unfold plusZero
      decide
    · rw [abs_of_nonneg (by omega : 0 ≤ 2*M-3),abs_neg,abs_of_nonneg (by omega : 0 ≤ 2*M-1)]
      omega
  · intro a b hab
    let x := a*M+b*(M-1)
    let z := a*(M-1)+b*(M-2)
    have hxz : plusZero x z := (geometricWord_iff_plusZero _ _ hdet _ _).mp hab
    have ha : a = (2-M)*x+(M-1)*z := by dsimp only [x,z]; ring
    have hb : b = (M-1)*x-M*z := by dsimp only [x,z]; ring
    rcases (plusZero_iff_opposite x z).mp hxz with ⟨hx,hz,_,_⟩|⟨hx,hz,_,_⟩
    · have ha₀ : 0 ≤ a := by rw [ha]; exact add_nonneg (mul_nonneg_of_nonpos_of_nonpos (by omega) hx.le) (mul_nonneg (by omega) hz.le)
      have hb₀ : b ≤ 0 := by rw [hb]; exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (by omega) hx.le).trans (mul_nonneg (by omega) hz.le))
      rw [abs_of_nonneg ha₀,abs_of_nonpos hb₀,ha,hb]
      have hX := mul_le_mul_of_nonneg_left (show 1 ≤ -x by omega) (show 0 ≤ 2*M-3 by omega)
      have hZ := mul_le_mul_of_nonneg_left (show 1 ≤ z by omega) (show 0 ≤ 2*M-1 by omega)
      linarith
    · have ha₀ : a ≤ 0 := by rw [ha]; exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg (by omega) hx.le) (mul_nonpos_of_nonneg_of_nonpos (by omega) hz.le)
      have hb₀ : 0 ≤ b := by rw [hb]; exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (by omega) hz.le).trans (mul_nonneg (by omega) hx.le))
      rw [abs_of_nonpos ha₀,abs_of_nonneg hb₀,ha,hb]
      have hX := mul_le_mul_of_nonneg_left (show 1 ≤ x by omega) (show 0 ≤ 2*M-3 by omega)
      have hZ := mul_le_mul_of_nonneg_left (show 1 ≤ -z by omega) (show 0 ≤ 2*M-1 by omega)
      linarith


end PeriodicAcoustic.Remark151
