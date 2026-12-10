import PeriodicAcoustic.Class37ReciprocalPolynomial
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Outer factorization of a strictly positive Laurent polynomial after
clearing its negative powers. -/

noncomputable section

open Polynomial

namespace PeriodicAcoustic.Class37

private theorem reciprocalStar_eval_zero_ne_zero {p : ℂ[X]} (hp : p ≠ 0) :
    (reciprocalStar p).eval 0 ≠ 0 := by
  rw [reciprocalStar,eval_zero_map,← coeff_zero_eq_eval_zero,coeff_zero_reverse]
  intro h
  apply leadingCoeff_ne_zero.mpr hp
  apply (show Function.Injective (starRingEnd ℂ) from star_injective)
  simpa using h

/-- On the unit circle the reciprocal conjugate is the conjugate
evaluation times the degree power of the argument. -/
theorem reciprocalStar_eval_of_norm_one (p : ℂ[X]) {z : ℂ} (hz : ‖z‖ = 1) :
    (reciprocalStar p).eval z = z^p.natDegree * star (p.eval z) := by
  have hmul : star z * z = 1 := by
    change (starRingEnd ℂ) z * z = 1
    rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,hz,one_pow,Complex.ofReal_one]
  have hne : star z ≠ 0 := by
    intro h
    rw [h,zero_mul] at hmul
    exact zero_ne_one hmul
  have hinv : (star z)⁻¹ = z := by
    apply inv_eq_of_mul_eq_one_left
    rw [mul_comm]
    exact hmul
  let := invertibleOfNonzero hne
  have h := eval₂_reverse_mul_pow (starRingEnd ℂ) (star z) p
  rw [invOf_eq_inv,hinv,eval₂_eq_eval_map] at h
  change _ = p.eval₂ (starRingEnd ℂ) ((starRingEnd ℂ) z) at h
  rw [eval₂_at_apply] at h
  calc
    (reciprocalStar p).eval z = (reciprocalStar p).eval z * (star z*z)^p.natDegree := by rw [hmul,one_pow,mul_one]
    _ = z^p.natDegree * star (p.eval z) := by
      rw [mul_pow,← mul_assoc,reciprocalStar,h,starRingEnd_apply,mul_comm]

private theorem reciprocalRoot_involution (r : ℂ) : (star (star r)⁻¹)⁻¹ = r := by
  rw [star_inv₀,star_star,inv_inv]

private theorem reciprocalRoot_norm (r : ℂ) : ‖(star r)⁻¹‖ = ‖r‖⁻¹ := by
  rw [norm_inv]
  exact congrArg Inv.inv (Complex.norm_conj r)

/-- A self-reciprocal polynomial with neither zero roots nor unit-circle
roots equals a scalar times the product of its outer factor and the
reciprocal conjugate of that factor. -/
theorem exists_outerFactor_of_reciprocalStar (p : ℂ[X]) (h0 : p.eval 0 ≠ 0)
    (hself : reciprocalStar p = p) (hcircle : ∀ z : ℂ, ‖z‖ = 1 → p.eval z ≠ 0) :
    ∃ (F : ℂ[X]) (c : ℂ), F.Monic ∧ p = C c*(F*reciprocalStar F) ∧
      p.natDegree = 2*F.natDegree ∧ ∀ r ∈ F.roots, 1 < ‖r‖ := by
  classical
  let outer := p.roots.filter (fun r : ℂ => 1 < ‖r‖)
  let F := (outer.map fun r => X-C r).prod
  have hMonic : F.Monic := monic_multisetProd_X_sub_C outer
  have hFroots : F.roots = outer := roots_multiset_prod_X_sub_C outer
  have hFcount (r : ℂ) : F.rootMultiplicity r = if 1 < ‖r‖ then p.rootMultiplicity r else 0 := by
    rw [← count_roots,hFroots]
    dsimp only [outer]
    rw [Multiset.count_filter,count_roots]
  have hFmem : ∀ r ∈ F.roots, 1 < ‖r‖ := by
    intro r hr
    rw [hFroots] at hr
    dsimp only [outer] at hr
    rw [Multiset.mem_filter] at hr
    exact hr.2
  have hF0 : F.eval 0 ≠ 0 := by
    intro hz
    have hh := hFmem 0 ((mem_roots hMonic.ne_zero).mpr hz)
    rw [norm_zero] at hh
    exact not_lt_of_ge zero_le_one hh
  have hQ0 := reciprocalStar_eval_zero_ne_zero hMonic.ne_zero
  have hQ : reciprocalStar F ≠ 0 := fun h => hQ0 (by simp [h])
  have hmul : F*reciprocalStar F ≠ 0 := mul_ne_zero hMonic.ne_zero hQ
  have hrEq : (F*reciprocalStar F).roots = p.roots := by
    apply Multiset.ext'
    intro r
    rw [count_roots,count_roots,rootMultiplicity_mul hmul,hFcount]
    by_cases hr : r = 0
    · subst r
      rw [rootMultiplicity_eq_zero hQ0,rootMultiplicity_eq_zero h0]
      simp
    have hr' : (star r)⁻¹ ≠ 0 := inv_ne_zero (star_ne_zero.mpr hr)
    have hRev := rootMultiplicity_reciprocalStar F hr'
    rw [reciprocalRoot_involution] at hRev
    have hRep := rootMultiplicity_reciprocalStar p hr
    rw [hself] at hRep
    rw [hRev,hFcount,reciprocalRoot_norm,hRep]
    rcases lt_trichotomy ‖r‖ 1 with hlt | heq | hgt
    · rw [ite_eq_right hlt.asymm,ite_eq_left ((one_lt_inv₀ (norm_pos_iff.mpr hr)).mpr hlt),zero_add]
    · simp only [heq,lt_self_iff_false,inv_one,ite_false,add_zero]
      exact (rootMultiplicity_eq_zero (hcircle r heq)).symm
    · rw [ite_eq_left hgt,ite_eq_right (inv_lt_one_of_one_lt₀ hgt).asymm,add_zero]
  let P := F*reciprocalStar F
  let c := p.leadingCoeff/P.leadingCoeff
  have hpProd : p = C c*P := calc
    p = C p.leadingCoeff * (p.roots.map fun r => X-C r).prod :=
      (IsAlgClosed.splits p).eq_prod_roots
    _ = C c*(C P.leadingCoeff * (P.roots.map fun r => X-C r).prod) := by
      rw [show P.roots = p.roots from hrEq,← mul_assoc,← C_mul,
        show c*P.leadingCoeff = p.leadingCoeff from div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hmul)]
    _ = C c*P := congrArg _ (IsAlgClosed.splits P).eq_prod_roots.symm
  have hDegree : (reciprocalStar F).natDegree = F.natDegree := by
    rw [reciprocalStar,natDegree_map_eq_of_injective (f := starRingEnd ℂ) star_injective,
      reverse_natDegree,natTrailingDegree_eq_zero.mpr (Or.inr (F.coeff_zero_eq_eval_zero ▸ hF0)),Nat.sub_zero]
  refine ⟨F,c,hMonic,hpProd,?_,hFmem⟩
  rw [(IsAlgClosed.splits p).natDegree_eq_card_roots,← hrEq,
    ← (IsAlgClosed.splits P).natDegree_eq_card_roots,natDegree_mul hMonic.ne_zero hQ,hDegree,two_mul]

/-- Strict positivity after removal of the degree power makes the
scalar in the reciprocal product a positive real number. -/
theorem exists_positive_outerFactor (p : ℂ[X]) (d : ℕ) (hd : p.natDegree = 2*d)
    (h0 : p.eval 0 ≠ 0) (hself : reciprocalStar p = p)
    (hpos : ∀ z : ℂ, ‖z‖ = 1 → ∃ a : ℝ, 0 < a ∧ p.eval z = z^d * (a : ℂ)) :
    ∃ (F : ℂ[X]) (c : ℝ),
      F.Monic ∧ F.natDegree = d ∧ 0 < c ∧ (∀ r ∈ F.roots, 1 < ‖r‖) ∧
      ∀ z : ℂ, ‖z‖ = 1 → p.eval z = z^d * ((c*‖F.eval z‖^2 : ℝ) : ℂ) := by
  have hcircle (z : ℂ) (hz : ‖z‖ = 1) : p.eval z ≠ 0 := by
    obtain ⟨a,ha,h⟩ := hpos z hz
    have hn : z ≠ 0 := fun he => by simp [he] at hz
    rw [h]
    exact mul_ne_zero (pow_ne_zero _ hn) (Complex.ofReal_ne_zero.mpr ha.ne')
  obtain ⟨F,k,hMonic,heq,hdegree,houter⟩ := exists_outerFactor_of_reciprocalStar p h0 hself hcircle
  have hFd : F.natDegree = d := by omega
  have hEval (z : ℂ) (hz : ‖z‖ = 1) :
      p.eval z = z^d * (k * (‖F.eval z‖^2 : ℝ)) := by
    calc
      p.eval z = k * (F.eval z * (z^d * star (F.eval z))) := by
        rw [heq,eval_mul,eval_C,eval_mul,reciprocalStar_eval_of_norm_one F hz,hFd]
      _ = z^d * (k * (‖F.eval z‖^2 : ℝ)) := by
        rw [← mul_left_comm (z^d)]
        change k*(z^d*(F.eval z*((starRingEnd ℂ) (F.eval z)))) = _
        rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
        ring
  obtain ⟨a,ha,haEq⟩ := hpos 1 norm_one
  have hFn : F.eval 1 ≠ 0 := by
    intro he
    have hbad := houter 1 ((mem_roots hMonic.ne_zero).mpr he)
    rw [norm_one] at hbad
    exact (lt_irrefl 1) hbad
  let n := ‖F.eval 1‖^2
  have hn : 0 < n := pow_pos (norm_pos_iff.mpr hFn) 2
  have hk : k = ((a/n : ℝ) : ℂ) := by
    rw [Complex.ofReal_div,eq_div_iff (Complex.ofReal_ne_zero.mpr hn.ne')]
    exact (by simpa only [one_pow,one_mul,n] using (hEval 1 norm_one).symm.trans haEq)
  refine ⟨F,a/n,hMonic,hFd,div_pos ha hn,houter,fun z hz => ?_⟩
  rw [hEval z hz,hk,Complex.ofReal_mul]

end PeriodicAcoustic.Class37
