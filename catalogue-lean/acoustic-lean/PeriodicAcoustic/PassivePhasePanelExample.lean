import Mathlib.Algebra.Order.Round
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The four comparison spectra of the passive-potential example of Class 201.
The assertions are about the explicit normalized free-level formula. -/

noncomputable section

open Set

namespace PeriodicAcoustic

def passivePanelFree (a b : ℝ) (m n : ℤ) : ℝ :=
  ((m : ℝ) + a)^2 + 2 * ((n : ℝ) + b)^2

def passivePanelSpectrum (c a b : ℝ) : Set ℝ :=
  { E | ∃ m n : ℤ, E - passivePanelFree a b m n ∈ Icc (0 : ℝ) c }

def passivePanelPhase₁ (j : Fin 4) : ℝ := if j.val % 2 = 1 then 1/2 else 0

def passivePanelPhase₂ (j : Fin 4) : ℝ := if 2 ≤ j.val then 1/2 else 0

private theorem passivePanel_residue (j : Fin 4) (m n : ℤ) :
    ∃ z : ℤ, 4 * passivePanelFree (passivePanelPhase₁ j) (passivePanelPhase₂ j) m n =
      ((4*z+(j.val : ℤ) : ℤ) : ℝ) := by
  fin_cases j
  · refine ⟨m^2+2*n^2,?_⟩
    norm_num [passivePanelPhase₁,passivePanelPhase₂,passivePanelFree]
  · refine ⟨m^2+m+2*n^2,?_⟩
    norm_num [passivePanelPhase₁,passivePanelPhase₂,passivePanelFree]
    ring
  · refine ⟨m^2+2*n^2+2*n,?_⟩
    norm_num [passivePanelPhase₁,passivePanelPhase₂,passivePanelFree]
    ring
  · refine ⟨m^2+m+2*n^2+2*n,?_⟩
    norm_num [passivePanelPhase₁,passivePanelPhase₂,passivePanelFree]
    ring

/-- The four half-lattice phases have no common energy if the passive
interval is shorter than `3/4`. The four starting levels would otherwise
occupy distinct integers in an interval of scaled length less than three. -/
theorem passivePanel_four_spectra_disjoint {c : ℝ} (hc : c < 3/4) :
    (⋂ j : Fin 4, passivePanelSpectrum c (passivePanelPhase₁ j) (passivePanelPhase₂ j)) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro E hE
  choose m n hmn using mem_iInter.mp hE
  choose z hz using fun j => passivePanel_residue j (m j) (n j)
  let Z (j : Fin 4) : ℤ := 4*z j + (j.val : ℤ)
  let J : ℤ := ⌈4*(E-c)⌉
  have hbounds (j : Fin 4) : J ≤ Z j ∧ Z j-J < 3 := by
    have h : E - passivePanelFree (passivePanelPhase₁ j) (passivePanelPhase₂ j) (m j) (n j) ∈ Icc 0 c := hmn j
    have he : (Z j : ℝ) = 4 * passivePanelFree (passivePanelPhase₁ j) (passivePanelPhase₂ j) (m j) (n j) := (hz j).symm
    have hjL : (4*(E-c) : ℝ) ≤ Z j := by linarith only [h.2,he]
    have hjU : (Z j : ℝ) ≤ 4*E := by linarith only [h.1,he]
    have hJ : (4*(E-c) : ℝ) ≤ J := Int.le_ceil _
    exact ⟨Int.ceil_le.mpr hjL, by exact_mod_cast (show (Z j : ℝ) - J < 3 by linarith only [hc,hjU,hJ])⟩
  let f (j : Fin 4) : Fin 3 := ⟨(Z j-J).toNat, by have h := hbounds j; omega⟩
  have hf : Function.Injective f := by
    intro i j h
    have h₁ := congrArg Fin.val h
    change (Z i-J).toNat = (Z j-J).toNat at h₁
    have he : Z i = Z j := by
      have hi := hbounds i
      have hj := hbounds j
      omega
    dsimp only [Z] at he
    exact Fin.ext (by omega)
  have hi := Fintype.card_le_of_injective f hf
  norm_num at hi

private theorem passivePanel_close_progression (d e : ℝ) (hd : d ≠ 0) (habs : |d| ≤ 1) :
    ∃ n : ℤ, |d*(n : ℝ)+e| ≤ 1/2 := by
  refine ⟨round (-e/d),?_⟩
  have he : d*((round (-e/d) : ℤ) : ℝ)+e = -d * (-e/d - (round (-e/d) : ℤ)) := by field_simp; ring
  rw [he,abs_mul,abs_neg]
  exact (mul_le_mul_of_nonneg_left (abs_sub_round (-e/d)) (abs_nonneg _)).trans
    (by linarith only [habs])

private theorem passivePanel_close_normalized_of_le (a a' b b' : ℝ)
    (ha : a ∈ Icc (0 : ℝ) (1/2)) (ha' : a' ∈ Icc (0 : ℝ) (1/2))
    (hb : b ∈ Icc (0 : ℝ) (1/2)) (hb' : b' ∈ Icc (0 : ℝ) (1/2)) (hbb : b' ≤ b) :
    ∃ m n m' n' : ℤ, |passivePanelFree a b m n - passivePanelFree a' b' m' n'| ≤ 1/2 := by
  by_cases hA : a = a'
  · subst a'
    by_cases hB : b = b'
    · subst b'; exact ⟨0,0,0,0,by simp⟩
    by_cases hsmall : b - b' ≤ 1/4
    · have hd0 : 0 < 4*(b-b') := by linarith [lt_of_le_of_ne hbb (Ne.symm hB)]
      obtain ⟨n,hn⟩ := passivePanel_close_progression (4*(b-b')) (2*b^2-2*b'^2) hd0.ne'
        (by rw [abs_of_pos hd0]; linarith)
      refine ⟨0,n,0,n,?_⟩
      simpa only [show passivePanelFree a b 0 n - passivePanelFree a b' 0 n =
        (4*(b-b'))*(n : ℝ)+(2*b^2-2*b'^2) by unfold passivePanelFree; push_cast; ring] using hn
    · by_cases hhalf : b-b' = 1/2
      · have he : b = 1/2 := by linarith only [hb.2,hb'.1,hhalf]
        have he' : b' = 0 := by linarith only [he,hhalf]
        exact ⟨0,0,0,0,by rw [he,he']; norm_num [passivePanelFree]⟩
      · have hd : 4*(b-b')-2 < 0 := by
          have hd' : b-b' ≤ 1/2 := by linarith only [hb.2,hb'.1]
          linarith [lt_of_le_of_ne hd' hhalf]
        obtain ⟨n,hn⟩ := passivePanel_close_progression (4*(b-b')-2) (2*b^2-2*b'^2-2*a-1) hd.ne
          (by rw [abs_of_neg hd]; linarith [lt_of_not_ge hsmall])
        refine ⟨n,n,n+1,n,?_⟩
        simpa only [show passivePanelFree a b n n - passivePanelFree a b' (n+1) n =
          (4*(b-b')-2)*(n : ℝ)+(2*b^2-2*b'^2-2*a-1) by unfold passivePanelFree; push_cast; ring] using hn
  · have hd : 2*(a-a') ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr hA)
    have hstep : |2*(a-a')| ≤ 1 := abs_le.mpr ⟨by linarith only [ha.1,ha'.2],by linarith only [ha.2,ha'.1]⟩
    obtain ⟨m,hm⟩ := passivePanel_close_progression (2*(a-a')) (a^2-a'^2+2*b^2-2*b'^2) hd hstep
    refine ⟨m,0,m,0,?_⟩
    simpa only [show passivePanelFree a b m 0 - passivePanelFree a' b' m 0 =
      (2*(a-a'))*(m : ℝ)+(a^2-a'^2+2*b^2-2*b'^2) by unfold passivePanelFree; push_cast; ring] using hm

private def passivePanelNormalize (a : ℝ) : ℝ := |a - round a|

private theorem passivePanelNormalize_mem (a : ℝ) : passivePanelNormalize a ∈ Icc (0 : ℝ) (1/2) :=
  ⟨abs_nonneg _,abs_sub_round a⟩

private theorem passivePanelNormalize_square (a : ℝ) (m : ℤ) :
    ∃ n : ℤ, ((n : ℝ) + a)^2 = ((m : ℝ) + passivePanelNormalize a)^2 := by
  by_cases h : 0 ≤ a - (round a : ℝ)
  · refine ⟨m-round a,?_⟩
    rw [passivePanelNormalize,abs_of_nonneg h]
    push_cast
    ring
  · refine ⟨-m-round a,?_⟩
    rw [passivePanelNormalize,abs_of_neg (lt_of_not_ge h)]
    push_cast
    ring

/-- For every pair of real phases there are two explicit free levels at
distance at most `1/2`, including all integer shifts and reflections. -/
theorem passivePanel_close_levels (a a' b b' : ℝ) :
    ∃ m n m' n' : ℤ, |passivePanelFree a b m n - passivePanelFree a' b' m' n'| ≤ 1/2 := by
  let p := passivePanelNormalize
  have hp (x : ℝ) := passivePanelNormalize_mem x
  have hn : ∃ m n m' n' : ℤ, |passivePanelFree (p a) (p b) m n - passivePanelFree (p a') (p b') m' n'| ≤ 1/2 := by
    rcases le_total (p b') (p b) with h | h
    · exact passivePanel_close_normalized_of_le _ _ _ _ (hp a) (hp a') (hp b) (hp b') h
    · obtain ⟨m,n,m',n',hm⟩ := passivePanel_close_normalized_of_le _ _ _ _ (hp a') (hp a) (hp b') (hp b) h
      exact ⟨m',n',m,n,by rwa [abs_sub_comm]⟩
  obtain ⟨m,n,m',n',h⟩ := hn
  obtain ⟨u,hu⟩ := passivePanelNormalize_square a m
  obtain ⟨v,hv⟩ := passivePanelNormalize_square b n
  obtain ⟨u',hu'⟩ := passivePanelNormalize_square a' m'
  obtain ⟨v',hv'⟩ := passivePanelNormalize_square b' n'
  refine ⟨u,v,u',v',?_⟩
  unfold passivePanelFree at h ⊢
  rwa [hu,hv,hu',hv']

/-- Every pair intersects once the passive interval has length at least
`1/2`, including pairs outside the four distinguished phases. -/
theorem passivePanel_pair_intersects {c : ℝ} (hc : 1/2 ≤ c) (a a' b b' : ℝ) :
    (passivePanelSpectrum c a b ∩ passivePanelSpectrum c a' b').Nonempty := by
  obtain ⟨m,n,m',n',h⟩ := passivePanel_close_levels a a' b b'
  let x := passivePanelFree a b m n
  let y := passivePanelFree a' b' m' n'
  have hh : |x-y| ≤ c := h.trans hc
  have hd := abs_le.mp hh
  exact ⟨max x y,
    ⟨m,n,sub_nonneg.mpr (le_max_left _ _),by apply sub_le_iff_le_add.mpr; exact max_le (by linarith) (by linarith [hd.1])⟩,
    ⟨m',n',sub_nonneg.mpr (le_max_right _ _),by apply sub_le_iff_le_add.mpr; exact max_le (by linarith [hd.2]) (by linarith)⟩⟩

/-- The threshold for the four-phase intersection is exact. -/
theorem passivePanel_four_spectra_threshold (c : ℝ) :
    (⋂ j : Fin 4, passivePanelSpectrum c (passivePanelPhase₁ j) (passivePanelPhase₂ j)).Nonempty ↔ 3/4 ≤ c := by
  constructor
  · intro h
    by_contra! hc
    exact (Set.not_nonempty_empty (α := ℝ)) (passivePanel_four_spectra_disjoint hc ▸ h)
  · intro hc
    refine ⟨3/4,mem_iInter.mpr ?_⟩
    intro j
    refine ⟨0,0,?_⟩
    have h : passivePanelFree (passivePanelPhase₁ j) (passivePanelPhase₂ j) 0 0 = (j.val : ℝ)/4 := by
      fin_cases j <;> norm_num [passivePanelPhase₁,passivePanelPhase₂,passivePanelFree]
    rw [h]
    have he : (j.val : ℝ) ≤ 3 := by exact_mod_cast (show j.val ≤ 3 by omega)
    exact ⟨by linarith, by linarith [show (0 : ℝ) ≤ j.val by positivity]⟩

/-- The pairwise threshold is exact on the full real phase space. -/
theorem passivePanel_pair_threshold (c : ℝ) :
    (∀ a a' b b' : ℝ, (passivePanelSpectrum c a b ∩ passivePanelSpectrum c a' b').Nonempty) ↔ 1/2 ≤ c := by
  refine ⟨fun h => ?_, passivePanel_pair_intersects⟩
  obtain ⟨E, ⟨m,n,hmn⟩, ⟨m',n',hmn'⟩⟩ := h 0 0 0 (1/2)
  let z : ℤ := m^2+2*n^2-(m'^2+2*n'^2+2*n')
  have he : passivePanelFree 0 0 m n - passivePanelFree 0 (1/2) m' n' = (z : ℝ)-1/2 := by
    unfold passivePanelFree z
    push_cast
    ring
  have hl : (1/2 : ℝ) ≤ |(z : ℝ)-1/2| := by
    rcases le_or_gt z 0 with h | h
    · have h' : (z : ℝ) ≤ 0 := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have h' : (1 : ℝ) ≤ z := by exact_mod_cast (show (1 : ℤ) ≤ z by omega)
      rw [abs_of_nonneg (by linarith)]
      linarith
  rw [← he] at hl
  exact hl.trans (abs_le.mpr ⟨by linarith only [hmn.2,hmn'.1],by linarith only [hmn.1,hmn'.2]⟩)

end PeriodicAcoustic
