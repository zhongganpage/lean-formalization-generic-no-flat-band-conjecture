import PeriodicAcoustic.R151AngularWordGeometry

/-! Explicit bounded words in the only high-charge corner patterns. -/

namespace PeriodicAcoustic.Remark151

local macro "corner_word" a:term "," b:term : tactic =>
  `(tactic| (
    refine ⟨$a,$b,?_,?_⟩
    · unfold geometricWord charge difference
      constructor
      · left; omega
      · dsimp only
        ring_nf
        first
        | rw [abs_of_nonneg (by omega)]
        | rw [abs_of_nonpos (by omega)]
        first
        | exact le_trans (by omega) (le_abs_self _)
        | exact le_trans (by omega) (neg_le_abs _)
    · rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ $a), abs_of_nonpos (by omega : $b ≤ (0 : ℤ))]
      omega))

private theorem close_corner_mid (M a b c d : ℤ) (hM : 6 ≤ M)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hl : a+b < c+d) (hh : a+b+c+d ≤ 2)
    (hdet : labelDet (M-a,M-b) (M-c,M-d) ≠ 0) :
    geometricWordWithin (M-a,M-b) (M-c,M-d) (4*M-3) := by
  have ha₂ : a ≤ 2 := by omega
  have hb₂ : b ≤ 2 := by omega
  have hc₂ : c ≤ 2 := by omega
  have hd₂ : d ≤ 2 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d
  all_goals first
    | omega
    | exfalso; apply hdet; unfold labelDet; dsimp; ring_nf; done
    | corner_word (2*M-2), -(2*M-1)
    | corner_word (2*M-3), -(2*M-1)

private theorem swap_coordinates (m n : Label) (B : ℤ) :
    geometricWordWithin (m.2,m.1) (n.2,n.1) B ↔ geometricWordWithin m n B := by
  suffices h : ∀ m n, geometricWordWithin m n B → geometricWordWithin (m.2,m.1) (n.2,n.1) B from
    ⟨h (m.2,m.1) (n.2,n.1), h m n⟩
  rintro m n ⟨a,b,⟨hn,hw⟩,hB⟩
  refine ⟨a,b,⟨hn,?_⟩,hB⟩
  change 10*|a*(m.2+m.1)+b*(n.2+n.1)| ≤ |a*(m.2-m.1)+b*(n.2-n.1)|
  rw [add_comm m.2,add_comm n.2,show a*(m.2-m.1)+b*(n.2-n.1) =
    -(a*(m.1-m.2)+b*(n.1-n.2)) by ring,abs_neg]
  exact hw

private theorem close_corner_adjacent (M : ℤ) (hM : 11 ≤ M) :
    geometricWordWithin (M,M) (M-1,M-2) (4*M-4) := by
  by_cases h15 : 15 ≤ M
  · let k := (2*M+1)/3
    have hk : 10 ≤ k := by dsimp [k]; omega
    have hk' : k ≤ 2*M-1 := by dsimp [k]; omega
    have hx : |3*k-2*M| ≤ 1 := abs_le.mpr (by dsimp [k]; omega)
    refine ⟨k-1,-k,⟨Or.inl (by omega),?_⟩,?_⟩
    · unfold charge difference
      dsimp only
      rw [show (k-1)*(M+M)+ -k*(M-1+(M-2)) = 3*k-2*M by ring,
        show (k-1)*(M-M)+ -k*(M-1-(M-2)) = -k by ring,
        abs_neg,abs_of_nonneg (by omega : 0 ≤ k)]
      omega
    · rw [abs_neg,abs_of_nonneg (by omega : 0 ≤ k-1),abs_of_nonneg (by omega : 0 ≤ k)]
      omega
  · interval_cases M
    · exact ⟨13,-15,by norm_num [geometricWord,charge,difference]⟩
    · exact ⟨7,-8,by norm_num [geometricWord,charge,difference]⟩
    · exact ⟨15,-17,by norm_num [geometricWord,charge,difference]⟩
    · exact ⟨17,-19,by norm_num [geometricWord,charge,difference]⟩

private theorem close_corner_large (M a b c d : ℤ) (hM : 11 ≤ M)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hl : a+b < c+d) (hh : a+b+c+d ≤ 3)
    (hdet : labelDet (M-a,M-b) (M-c,M-d) ≠ 0) :
    geometricWordWithin (M-a,M-b) (M-c,M-d) (4*M-4) := by
  have ha₃ : a ≤ 3 := by omega
  have hb₃ : b ≤ 3 := by omega
  have hc₃ : c ≤ 3 := by omega
  have hd₃ : d ≤ 3 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d
  all_goals first
    | omega
    | exfalso; apply hdet; unfold labelDet; dsimp; ring_nf; done
    | simpa only [sub_zero] using close_corner_adjacent M hM
    | simpa only [sub_zero] using (swap_coordinates (M,M) (M-1,M-2) (4*M-4)).2 (close_corner_adjacent M hM)
    | corner_word (2*M-3), -(2*M-2)
    | corner_word (2*M-4), -(2*M-2)
    | corner_word (2*M-4), -(2*M-1)

private theorem orientLabels {M B : ℤ}
    (f : ∀ m n : Label, boundedLabel M m → boundedLabel M n → labelDet m n ≠ 0 →
      0 ≤ charge n → charge n ≤ charge m → geometricWordWithin m n B)
    (m n : Label) (hm : boundedLabel M m) (hn : boundedLabel M n) (h : labelDet m n ≠ 0) :
    geometricWordWithin m n B := by
  have hup (m n : Label) (hm : boundedLabel M m) (hn : boundedLabel M n)
      (h : labelDet m n ≠ 0) (hqm : 0 ≤ charge m) (hqn : 0 ≤ charge n) :
      geometricWordWithin m n B := by
    rcases le_total (charge n) (charge m) with hmn|hnm
    · exact f m n hm hn h hqn hmn
    · apply (geometricWordWithin_swap m n B).mpr
      apply f n m hn hm _ hqm hnm
      rwa [show labelDet n m = -labelDet m n by unfold labelDet; ring, neg_ne_zero]
  have bflip (p : Label) (hp : boundedLabel M p) : boundedLabel M (-p.1,-p.2) := by
    simpa only [boundedLabel,abs_neg] using hp
  have dleft (p q : Label) (h : labelDet p q ≠ 0) : labelDet (-p.1,-p.2) q ≠ 0 := by
    rwa [show labelDet (-p.1,-p.2) q = -labelDet p q by unfold labelDet; dsimp; ring, neg_ne_zero]
  have dright (p q : Label) (h : labelDet p q ≠ 0) : labelDet p (-q.1,-q.2) ≠ 0 := by
    rwa [show labelDet p (-q.1,-q.2) = -labelDet p q by unfold labelDet; dsimp; ring, neg_ne_zero]
  have qflip (p : Label) (hp : charge p < 0) : 0 ≤ charge (-p.1,-p.2) := by
    unfold charge at hp ⊢
    dsimp
    omega
  rcases le_or_gt 0 (charge m) with hqm|hqm <;> rcases le_or_gt 0 (charge n) with hqn|hqn
  · exact hup m n hm hn h hqm hqn
  · exact (geometricWordWithin_flipRight m n B).mp
      (hup m (-n.1,-n.2) hm (bflip n hn) (dright _ _ h) hqm (qflip n hqn))
  · exact (geometricWordWithin_flipLeft m n B).mp
      (hup (-m.1,-m.2) n (bflip m hm) hn (dleft _ _ h) (qflip m hqm) hqn)
  · exact (geometricWordWithin_flipLeft m n B).mp ((geometricWordWithin_flipRight (-m.1,-m.2) n B).mp
      (hup (-m.1,-m.2) (-n.1,-n.2) (bflip m hm) (bflip n hn) (dright _ _ (dleft _ _ h))
        (qflip m hqm) (qflip n hqn)))

private theorem between_corners (M t : ℤ) (hM : 6 ≤ M) (ht : t ≤ 4)
    (close : ∀ a b c d : ℤ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → a+b < c+d →
      a+b+c+d ≤ t-1 → labelDet (M-a,M-b) (M-c,M-d) ≠ 0 →
      geometricWordWithin (M-a,M-b) (M-c,M-d) (4*M-t))
    (m n : Label) (hm : boundedLabel M m) (hn : boundedLabel M n) (h : labelDet m n ≠ 0) :
    geometricWordWithin m n (4*M-t) := by
  apply orientLabels _ m n hm hn h
  clear m n hm hn h
  intro m n hm hn h hqn hqm
  by_cases hbound : charge m+charge n ≤ 4*M-t
  · apply geometricWordWithin_mono (geometricWordWithin_charge_bound m n)
    rw [abs_of_nonneg hqn,abs_of_nonneg (hqn.trans hqm)]
    exact max_le (by omega) hbound
  by_cases hsame : charge m = charge n
  · refine ⟨1,-1,⟨Or.inl one_ne_zero,?_⟩,?_⟩
    · simp [hsame]
    · norm_num; omega
  obtain ⟨mx,mz⟩ := m
  obtain ⟨nx,nz⟩ := n
  let a := M-mx
  let b := M-mz
  let c := M-nx
  let d := M-nz
  have hm' : (M-a,M-b) = (mx,mz) := Prod.ext (by dsimp [a]; omega) (by dsimp [b]; omega)
  have hn' : (M-c,M-d) = (nx,nz) := Prod.ext (by dsimp [c]; omega) (by dsimp [d]; omega)
  rw [← hm', ← hn'] at h ⊢
  have ha := (abs_le.mp hm.1).2
  have hb := (abs_le.mp hm.2).2
  have hc := (abs_le.mp hn.1).2
  have hd := (abs_le.mp hn.2).2
  unfold charge at hbound hsame hqm
  dsimp at ha hb hc hd hbound hsame hqm
  exact close a b c d (by dsimp [a]; omega) (by dsimp [b]; omega) (by dsimp [c]; omega)
    (by dsimp [d]; omega) (by dsimp [a,b,c,d]; omega) (by dsimp [a,b,c,d]; omega) h

theorem geometricWordWithin_middle {M : ℤ} (hM : 6 ≤ M) {m n : Label}
    (hm : boundedLabel M m) (hn : boundedLabel M n) (h : labelDet m n ≠ 0) :
    geometricWordWithin m n (4*M-3) := by
  apply between_corners M 3 hM (by decide) _ m n hm hn h
  exact fun a b c d => close_corner_mid M a b c d hM

theorem geometricWordWithin_late {M : ℤ} (hM : 11 ≤ M) {m n : Label}
    (hm : boundedLabel M m) (hn : boundedLabel M n) (h : labelDet m n ≠ 0) :
    geometricWordWithin m n (4*M-4) := by
  apply between_corners M 4 (by omega) (by decide) _ m n hm hn h
  exact fun a b c d => close_corner_large M a b c d hM


end PeriodicAcoustic.Remark151
