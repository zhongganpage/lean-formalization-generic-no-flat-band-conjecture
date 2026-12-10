import PeriodicAcoustic.Class37FejerRiesz
import PeriodicAcoustic.Class37OuterPolynomialPhase

/-! The finite Hermitian Laurent sum admits a strictly outer factor,
including when the nominal top coefficients vanish. -/

noncomputable section

open Polynomial
open scoped BigOperators

namespace PeriodicAcoustic.Class37

/-- Evaluate the Laurent sum from axial labels -M through M. -/
def axialLaurentValue (M : ℕ) (a : ℤ → ℂ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.Icc (-(M : ℤ)) M, a j*z^j

private def clearedAxialLaurent (d : ℕ) (a : ℤ → ℂ) : ℂ[X] :=
  ∑ j ∈ Finset.Icc (-(d : ℤ)) d, monomial (j+d).toNat (a j)

private theorem coeff_clearedAxialLaurent (d : ℕ) (a : ℤ → ℂ) (n : ℕ) :
    (clearedAxialLaurent d a).coeff n = if n ≤ 2*d then a ((n:ℤ)-d) else 0 := by
  classical
  rw [clearedAxialLaurent,finsetSum_coeff]
  by_cases hn : n ≤ 2*d
  · rw [ite_eq_left hn,Finset.sum_eq_single_of_mem ((n:ℤ)-d) (by rw [Finset.mem_Icc]; omega)]
    · rw [coeff_monomial,show ((n:ℤ)-d+d).toNat = n by omega,ite_eq_left rfl]
    · intro j hj hne
      rw [Finset.mem_Icc] at hj
      rw [coeff_monomial,ite_eq_right (show (j+d).toNat ≠ n by omega)]
  · rw [ite_eq_right hn]
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [coeff_monomial,ite_eq_right (show (j+d).toNat ≠ n by omega)]

private theorem eval_clearedAxialLaurent (d : ℕ) (a : ℤ → ℂ) {z : ℂ} (hz : z ≠ 0) :
    (clearedAxialLaurent d a).eval z = z^d*axialLaurentValue d a z := by
  rw [clearedAxialLaurent,axialLaurentValue,eval_finsetSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hnon : 0 ≤ j+(d:ℤ) := by rw [Finset.mem_Icc] at hj; omega
  rw [eval_monomial,← zpow_natCast,Int.toNat_of_nonneg hnon,zpow_add₀ hz,zpow_natCast]
  ring

private theorem exists_outerFactor_of_axialLaurent_top (d : ℕ) (a : ℤ → ℂ)
    (hsym : ∀ j, a (-j) = star (a j)) (htop : a d ≠ 0)
    (hpos : ∀ z : ℂ, ‖z‖ = 1 → ∃ w : ℝ, 0 < w ∧ axialLaurentValue d a z = (w : ℂ)) :
    ∃ (F : ℂ[X]) (c : ℝ), F.Monic ∧ F.natDegree = d ∧ 0 < c ∧
      (∀ r ∈ F.roots, 1 < ‖r‖) ∧
      ∀ z : ℂ, ‖z‖ = 1 → axialLaurentValue d a z = ((c*‖F.eval z‖^2 : ℝ) : ℂ) := by
  let p := clearedAxialLaurent d a
  have hpCoeff (n : ℕ) : p.coeff n = if n ≤ 2*d then a ((n:ℤ)-d) else 0 :=
    coeff_clearedAxialLaurent d a n
  have hpBound : p.natDegree ≤ 2*d := natDegree_le_iff_coeff_eq_zero.mpr fun n hn => by
    rw [hpCoeff,ite_eq_right (not_le_of_gt hn)]
  have hCoeff : p.coeff (2*d) = a d := by
    rw [hpCoeff,ite_eq_left le_rfl,show ((2*d:ℕ):ℤ)-d = d by omega]
  have hpDegree : p.natDegree = 2*d :=
    natDegree_eq_of_le_of_coeff_ne_zero hpBound (hCoeff ▸ htop)
  have hp0 : p.eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero,hpCoeff,ite_eq_left (Nat.zero_le _),
      Nat.cast_zero,zero_sub,hsym]
    exact star_ne_zero.mpr htop
  have hpSelf : reciprocalStar p = p := by
    ext n
    by_cases hn : n ≤ 2*d
    · rw [reciprocalStar,coeff_map,coeff_reverse,hpDegree,revAt_le hn,
        hpCoeff,ite_eq_left (Nat.sub_le _ _),hpCoeff,ite_eq_left hn]
      rw [show ((2*d-n:ℕ):ℤ)-d = -((n:ℤ)-d) by omega,hsym,starRingEnd_apply,star_star]
    · have hn' : p.reverse.natDegree < n :=
        (reverse_natDegree_le p).trans_lt (hpDegree ▸ lt_of_not_ge hn)
      rw [reciprocalStar,coeff_map,coeff_eq_zero_of_natDegree_lt hn',map_zero,
        hpCoeff,ite_eq_right hn]
  have hpPos (z : ℂ) (hz : ‖z‖ = 1) :
      ∃ w : ℝ, 0 < w ∧ p.eval z = z^d*(w : ℂ) := by
    have hn : z ≠ 0 := fun h => by simp [h] at hz
    obtain ⟨w,hw,h⟩ := hpos z hz
    exact ⟨w,hw,(eval_clearedAxialLaurent d a hn).trans (congrArg (z^d*·) h)⟩
  obtain ⟨F,c,hm,hd,hc,hr,h⟩ := exists_positive_outerFactor p d hpDegree hp0 hpSelf hpPos
  refine ⟨F,c,hm,hd,hc,hr,fun z hz => ?_⟩
  have hn : z ≠ 0 := fun he => by simp [he] at hz
  apply mul_left_cancel₀ (pow_ne_zero d hn)
  exact (eval_clearedAxialLaurent d a hn).symm.trans (h z hz)

/-- A positive Hermitian Laurent sum has an outer factor whose degree
is at most its nominal degree. The root list includes multiplicities. -/
theorem exists_positive_outerFactor_axialLaurent (M : ℕ) (a : ℤ → ℂ)
    (hsym : ∀ j, a (-j) = star (a j))
    (hpos : ∀ z : ℂ, ‖z‖ = 1 → ∃ w : ℝ, 0 < w ∧ axialLaurentValue M a z = (w : ℂ)) :
    ∃ (roots : List ℂ) (c : ℝ), roots.length ≤ M ∧ 0 < c ∧
      (∀ r ∈ roots, 1 < ‖r‖) ∧
      ∀ z : ℂ, ‖z‖ = 1 →
        axialLaurentValue M a z = ((c*‖(linearFactorPolynomial roots).eval z‖^2 : ℝ) : ℂ) := by
  classical
  let B (d : ℕ) := ∀ j ∈ Finset.Icc (-(M:ℤ)) M, j ∉ Finset.Icc (-(d:ℤ)) d → a j = 0
  have hB : ∃ d, B d := ⟨M,fun _ hj h => (h hj).elim⟩
  let d := Nat.find hB
  have hBd : B d := Nat.find_spec hB
  have hdM : d ≤ M := Nat.find_min' hB (fun _ hj h => (h hj).elim)
  have hTrim (z : ℂ) : axialLaurentValue d a z = axialLaurentValue M a z := by
    apply Finset.sum_subset
    · intro j hj
      rw [Finset.mem_Icc] at hj ⊢
      omega
    · intro j hj hsmall
      rw [hBd j hj hsmall,zero_mul]
  have hTop : a d ≠ 0 := by
    intro h
    by_cases hd : d = 0
    · obtain ⟨w,hw,he⟩ := hpos 1 norm_one
      rw [← hTrim,hd,axialLaurentValue] at he
      rw [hd,Nat.cast_zero] at h
      norm_num at he
      rw [h] at he
      exact (Complex.ofReal_ne_zero.mpr hw.ne') he.symm
    · have hprev : B (d-1) := by
        intro j hj hj'
        by_cases hjd : j ∈ Finset.Icc (-(d:ℤ)) d
        · rw [Finset.mem_Icc] at hjd hj'
          have he : j = (d:ℤ) ∨ j = -(d:ℤ) := by omega
          rcases he with he | he
          · exact he ▸ h
          · rw [he,hsym,h,star_zero]
        · exact hBd j hj hjd
      have hh : d ≤ d-1 := Nat.find_min' hB hprev
      omega
  obtain ⟨F,c,hMonic,hdegree,hc,hOut,h⟩ :=
    exists_outerFactor_of_axialLaurent_top d a hsym hTop (by simpa only [hTrim] using hpos)
  let roots := F.roots.toList
  have hRoots : roots.length = d := by
    rw [Multiset.length_toList,← (IsAlgClosed.splits F).natDegree_eq_card_roots,hdegree]
  have hList : linearFactorPolynomial roots = F := by
    unfold linearFactorPolynomial
    rw [← Multiset.prod_coe,← Multiset.map_coe,Multiset.coe_toList]
    exact ((IsAlgClosed.splits F).eq_prod_roots_of_monic hMonic).symm
  refine ⟨roots,c,hRoots.trans_le hdM,hc,?_,fun z hz => ?_⟩
  · intro r hr
    exact hOut r (Multiset.mem_toList.mp hr)
  · rw [hList,← hTrim]
    exact h z hz

end PeriodicAcoustic.Class37
