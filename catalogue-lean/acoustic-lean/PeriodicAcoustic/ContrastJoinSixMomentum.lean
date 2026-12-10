import PeriodicAcoustic.ContrastJoinMomentum
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! Momentum geometry at the contrast-two join. Once a momentum from the
triple lowest shell is chosen, perpendicular momenta in each two-shift
shell lie on a single line. Two such lines determine the original upper
momentum up to sign. -/

open scoped BigOperators

namespace PeriodicAcoustic

/-- The old momentum direction at the two-shift phase with axis `j`
unshifted. For an upper momentum `p`, it is `p - 3 pⱼ eⱼ`. -/
def contrastJoinSixDirection (p : Index) (j : Fin 3) : Index :=
  fun i => if i = j then -2*p i else p i

theorem contrastJoinSixDirection_eq_sub_single (p : Index) (j : Fin 3) :
    contrastJoinSixDirection p j = p - Pi.single j (3*p j) := by
  funext i
  by_cases h : i = j
  · subst i
    simp [contrastJoinSixDirection]
    ring
  · simp [contrastJoinSixDirection,h]

private def cubeIndex (t : Fin 3 → Fin 3) : Index :=
  fun j => (t j : ℤ) - 1

private def cubeShell (axes : Finset (Fin 3)) (s : ℤ) : Finset (Fin 3 → Fin 3) :=
  Finset.univ.filter fun t => halfShiftAxesFreeLevel axes (cubeIndex t) = s

private theorem exists_cubeShell_index (axes : Finset (Fin 3)) (s : ℤ) (n : Index)
    (hn : halfShiftAxesFreeLevel axes n = s) (hs : s ≤ 6) :
    ∃ t ∈ cubeShell axes s, cubeIndex t = n := by
  have hb (j : Fin 3) : -1 ≤ n j ∧ n j ≤ 1 := by
    have hi : halfShiftMomentumIndex axes n j ^ 2 ≤ s :=
      (Finset.single_le_sum (f := fun i => halfShiftMomentumIndex axes n i ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans_eq hn
    have hsq : halfShiftMomentumIndex axes n j ^ 2 < (3 : ℤ)^2 := by omega
    have ha : |halfShiftMomentumIndex axes n j| < 3 := by
      apply (sq_lt_sq₀ (abs_nonneg _) (by norm_num)).mp
      simpa only [sq_abs] using hsq
    have h := abs_lt.mp ha
    simp only [halfShiftMomentumIndex] at h
    split_ifs at h <;> omega
  let t (j : Fin 3) : Fin 3 := ⟨(n j+1).toNat, by have := hb j; omega⟩
  have ht : cubeIndex t = n := by
    funext j
    have hj := hb j
    dsimp [cubeIndex,t]
    omega
  exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht.symm ▸ hn⟩, ht⟩

set_option maxRecDepth 8192 in
private theorem levelThreeCheck :
    ∀ n ∈ cubeShell Finset.univ 3, ∀ j : Fin 3,
      (halfShiftMomentumIndex Finset.univ (cubeIndex n) j).natAbs = 1 := by
  decide +kernel

/-- Every component of a normalized triple lowest-shell momentum is
either one or minus one. -/
theorem contrastJoinSix_tripleMomentum_natAbs (n : Index)
    (hn : halfShiftAxesFreeLevel Finset.univ n = 3) (j : Fin 3) :
    (halfShiftMomentumIndex Finset.univ n j).natAbs = 1 := by
  obtain ⟨t,ht,rfl⟩ := exists_cubeShell_index _ _ n hn (by decide)
  exact levelThreeCheck t ht j

theorem contrastJoinSix_tripleMomentum_ne_zero (n : Index)
    (hn : halfShiftAxesFreeLevel Finset.univ n = 3) (j : Fin 3) :
    halfShiftMomentumIndex Finset.univ n j ≠ 0 := by
  intro h
  have ha := contrastJoinSix_tripleMomentum_natAbs n hn j
  simp [h] at ha

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem oldMomentumLineCheck :
    ∀ j : Fin 3, ∀ m ∈ cubeShell Finset.univ 3, ∀ n ∈ cubeShell (Finset.univ.erase j) 6,
      halfShiftMomentumDot (Finset.univ.erase j) Finset.univ (cubeIndex n) (cubeIndex m) = 0 →
      let p := halfShiftMomentumIndex Finset.univ (cubeIndex m)
      let q := halfShiftMomentumIndex (Finset.univ.erase j) (cubeIndex n)
      q = contrastJoinSixDirection p j ∨ q = -contrastJoinSixDirection p j := by
  decide +kernel

/-- A perpendicular level-six momentum at the phase leaving `j`
unshifted is one of the two signs of the corresponding old direction. -/
theorem contrastJoinSix_oldMomentum_eq_direction_or_neg (j : Fin 3) (n m : Index)
    (hn : halfShiftAxesFreeLevel (Finset.univ.erase j) n = 6)
    (hm : halfShiftAxesFreeLevel Finset.univ m = 3)
    (hdot : halfShiftMomentumDot (Finset.univ.erase j) Finset.univ n m = 0) :
    let p := halfShiftMomentumIndex Finset.univ m
    let q := halfShiftMomentumIndex (Finset.univ.erase j) n
    q = contrastJoinSixDirection p j ∨ q = -contrastJoinSixDirection p j := by
  obtain ⟨t,ht,rfl⟩ := exists_cubeShell_index _ _ n hn (by decide)
  obtain ⟨u,hu,rfl⟩ := exists_cubeShell_index _ _ m hm (by decide)
  exact oldMomentumLineCheck j u hu t ht hdot

/-- Two distinct choices of unshifted axis produce independent
directions over any characteristic-zero field. -/
theorem contrastJoinSix_directions_scalar_independent {K : Type*} [_root_.Field K] [CharZero K]
    {p : Index} (hp : ∀ i, p i ≠ 0) {j l : Fin 3} (hjl : j ≠ l) {c d : K}
    (h : ∀ i, c*(contrastJoinSixDirection p j i : K) + d*(contrastJoinSixDirection p l i : K) = 0) :
    c = 0 ∧ d = 0 := by
  have hj : -2*c + d = 0 := by
    have ht := h j
    simp [contrastJoinSixDirection,hjl] at ht
    have hz : (-2*c+d)*(p j : K) = 0 := by linear_combination ht
    exact (mul_eq_zero.mp hz).resolve_right (by exact_mod_cast hp j)
  have hl : c - 2*d = 0 := by
    have ht := h l
    simp [contrastJoinSixDirection,hjl.symm] at ht
    have hz : (c-2*d)*(p l : K) = 0 := by linear_combination ht
    exact (mul_eq_zero.mp hz).resolve_right (by exact_mod_cast hp l)
  have hc : c = 0 := by
    have hz : (-3 : K)*c = 0 := by linear_combination 2*hj + hl
    exact (mul_eq_zero.mp hz).resolve_left (by norm_num)
  exact ⟨hc,by simpa only [hc,mul_zero,zero_add] using hj⟩

theorem contrastJoinSix_directions_linearIndependent {K : Type*} [_root_.Field K] [CharZero K]
    {p : Index} (hp : ∀ i, p i ≠ 0) {j l : Fin 3} (hjl : j ≠ l) :
    LinearIndependent K ![fun i => (contrastJoinSixDirection p j i : K),
      fun i => (contrastJoinSixDirection p l i : K)] := by
  apply LinearIndependent.pair_iff.mpr
  intro c d h
  exact contrastJoinSix_directions_scalar_independent hp hjl (fun i => congrFun h i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem upperMomentumLineCheck :
    ∀ j l : Fin 3, j ≠ l →
      ∀ m ∈ cubeShell Finset.univ 3, ∀ n ∈ cubeShell Finset.univ 3,
      let p := halfShiftMomentumIndex Finset.univ (cubeIndex m)
      let q := halfShiftMomentumIndex Finset.univ (cubeIndex n)
      (∑ i, contrastJoinSixDirection p j i*q i) = 0 →
      (∑ i, contrastJoinSixDirection p l i*q i) = 0 → q = p ∨ q = -p := by
  decide +kernel

/-- The only triple lowest-shell momenta perpendicular to two distinct
old directions associated with `p` are `p` and `-p`. -/
theorem contrastJoinSix_tripleMomentum_eq_or_neg_of_direction_dots {j l : Fin 3} (hjl : j ≠ l)
    (m n : Index) (hm : halfShiftAxesFreeLevel Finset.univ m = 3)
    (hn : halfShiftAxesFreeLevel Finset.univ n = 3)
    (hj : ∑ i, contrastJoinSixDirection (halfShiftMomentumIndex Finset.univ m) j i *
      halfShiftMomentumIndex Finset.univ n i = 0)
    (hl : ∑ i, contrastJoinSixDirection (halfShiftMomentumIndex Finset.univ m) l i *
      halfShiftMomentumIndex Finset.univ n i = 0) :
    halfShiftMomentumIndex Finset.univ n = halfShiftMomentumIndex Finset.univ m ∨
      halfShiftMomentumIndex Finset.univ n = -halfShiftMomentumIndex Finset.univ m := by
  obtain ⟨u,hu,rfl⟩ := exists_cubeShell_index _ _ m hm (by decide)
  obtain ⟨t,ht,rfl⟩ := exists_cubeShell_index _ _ n hn (by decide)
  exact upperMomentumLineCheck j l hjl u hu t ht hj hl

/-- The same upper-shell constraint stated using actual old momenta in
the two phases. -/
theorem contrastJoinSix_tripleMomentum_eq_or_neg_of_old_dots {j l : Fin 3} (hjl : j ≠ l)
    (m n x y : Index) (hm : halfShiftAxesFreeLevel Finset.univ m = 3)
    (hn : halfShiftAxesFreeLevel Finset.univ n = 3)
    (hx : halfShiftAxesFreeLevel (Finset.univ.erase j) x = 6)
    (hy : halfShiftAxesFreeLevel (Finset.univ.erase l) y = 6)
    (hxm : halfShiftMomentumDot (Finset.univ.erase j) Finset.univ x m = 0)
    (hym : halfShiftMomentumDot (Finset.univ.erase l) Finset.univ y m = 0)
    (hxn : halfShiftMomentumDot (Finset.univ.erase j) Finset.univ x n = 0)
    (hyn : halfShiftMomentumDot (Finset.univ.erase l) Finset.univ y n = 0) :
    halfShiftMomentumIndex Finset.univ n = halfShiftMomentumIndex Finset.univ m ∨
      halfShiftMomentumIndex Finset.univ n = -halfShiftMomentumIndex Finset.univ m := by
  have hdir (i : Fin 3) (z : Index)
      (hz : halfShiftAxesFreeLevel (Finset.univ.erase i) z = 6)
      (hzm : halfShiftMomentumDot (Finset.univ.erase i) Finset.univ z m = 0)
      (hzn : halfShiftMomentumDot (Finset.univ.erase i) Finset.univ z n = 0) :
      ∑ k, contrastJoinSixDirection (halfShiftMomentumIndex Finset.univ m) i k *
        halfShiftMomentumIndex Finset.univ n k = 0 := by
    rcases contrastJoinSix_oldMomentum_eq_direction_or_neg i z m hz hm hzm with hpos | hneg
    · simpa only [halfShiftMomentumDot,hpos] using hzn
    · simpa only [halfShiftMomentumDot,hneg,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib,
        neg_eq_zero] using hzn
  exact contrastJoinSix_tripleMomentum_eq_or_neg_of_direction_dots hjl m n hm hn
    (hdir j x hx hxm hxn) (hdir l y hy hym hyn)

end PeriodicAcoustic
