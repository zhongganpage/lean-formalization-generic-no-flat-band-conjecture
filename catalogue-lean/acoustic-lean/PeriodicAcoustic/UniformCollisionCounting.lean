import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Finset.Max

/-! Uniform bounds on the projection of a compact collision relation.
Local real scalar certificates suffice, including one real component of a
complex analytic resultant with a nonvanishing derivative. -/

noncomputable section

open Set
open scoped ENat BigOperators

namespace PeriodicAcoustic

/-- An interval on which the `n`-th derivative never vanishes has at most
`n` distinct zeros, by repeated application of Rolle's theorem. -/
theorem encard_zeros_Ioo_le_of_iteratedDeriv_ne_zero (a b : ℝ) (n : ℕ) (f : ℝ → ℝ)
    (hc : ∀ m < n, ContinuousOn (iteratedDeriv m f) (Ioo a b))
    (hn : ∀ t ∈ Ioo a b, iteratedDeriv n f t ≠ 0) :
    {t ∈ Ioo a b | f t = 0}.encard ≤ n := by
  classical
  induction n generalizing f with
  | zero =>
    have he : {t ∈ Ioo a b | f t = 0} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun t h => (by simpa using hn t h.1 : f t ≠ 0) h.2
    rw [he, encard_empty, Nat.cast_zero]
  | succ n ih =>
    let T := {t ∈ Ioo a b | deriv f t = 0}
    have hT : T.encard ≤ n := ih (deriv f)
      (fun m hm => by rw [← iteratedDeriv_succ']; exact hc (m+1) (Nat.succ_lt_succ hm))
      (by rwa [← iteratedDeriv_succ'])
    by_contra! hbad
    have hbound : ((n+1 : ℕ) : ℕ∞) + 1 ≤ {t ∈ Ioo a b | f t = 0}.encard :=
      ENat.natCast_add_one_le_iff.mpr hbad
    obtain ⟨S,hS,hScard⟩ := exists_subset_encard_eq hbound
    have haux : ((n+1 : ℕ) : ℕ∞) + 1 = ((n+2 : ℕ) : ℕ∞) := by norm_cast
    have hSf : S.Finite := finite_of_encard_le_coe (k := n+2) (hScard.trans haux).le
    let S' := hSf.toFinset
    let T' := (finite_of_encard_le_coe hT).toFinset
    have hle : S'.card ≤ (T' \ S').card + 1 := by
      apply Finset.card_le_sdiff_of_interleaved
      intro x hx y hy hxy _
      have hx' := hS (hSf.mem_toFinset.mp hx)
      have hy' := hS (hSf.mem_toFinset.mp hy)
      have hxy' : Icc x y ⊆ Ioo a b := fun z hz => ⟨hx'.1.1.trans_le hz.1,hz.2.trans_lt hy'.1.2⟩
      have hf : ContinuousOn f (Ioo a b) := by simpa using hc 0 (Nat.zero_lt_succ n)
      obtain ⟨z,hz,hzero⟩ := exists_deriv_eq_zero hxy (hf.mono hxy') (hx'.2.trans hy'.2.symm)
      exact ⟨z,(finite_of_encard_le_coe hT).mem_toFinset.mpr ⟨hxy' ⟨hz.1.le,hz.2.le⟩,hzero⟩,hz⟩
    have hs' : S'.card = n+2 := by
      exact_mod_cast (hSf.encard_eq_coe_toFinset_card.symm.trans (hScard.trans haux) :
        ((S'.card : ℕ) : ℕ∞) = ((n+2 : ℕ) : ℕ∞))
    have ht' : T'.card ≤ n := by
      exact_mod_cast ((finite_of_encard_le_coe hT).encard_eq_coe_toFinset_card.symm.le.trans hT :
        ((T'.card : ℕ) : ℕ∞) ≤ n)
    have hsub : (T' \ S').card ≤ T'.card := Finset.card_le_card Finset.sdiff_subset
    omega

/-- Local zero bounds on parameter intervals combine to bound the number
of distinct adjustment parameters of every member of a compact family.
The energy neighborhoods and the functions encoding collisions may vary. -/
theorem uniform_collision_projection_encard_le {X : Type*} [TopologicalSpace X]
    (S : Set (X × (ℝ × ℝ))) (hS : IsCompact S)
    (hlocal : ∀ p ∈ S, ∃ (U : Set X) (a b : ℝ) (W : Set ℝ) (m : ℕ) (g : X → ℝ → ℝ),
      IsOpen U ∧ IsOpen W ∧ p.1 ∈ U ∧ p.2.1 ∈ Ioo a b ∧ p.2.2 ∈ W ∧
      (∀ x ∈ U, ∀ l < m, ContinuousOn (iteratedDeriv l (g x)) (Ioo a b)) ∧
      (∀ x ∈ U, ∀ s ∈ Ioo a b, iteratedDeriv m (g x) s ≠ 0) ∧
      (∀ x ∈ U, ∀ s ∈ Ioo a b, ∀ E ∈ W, (x,s,E) ∈ S → g x s = 0)) :
    ∃ N : ℕ, ∀ x, {s | ∃ E, (x,s,E) ∈ S}.encard ≤ N := by
  classical
  choose U a b W m g hU hW hx hs hE hcont hnon hvan using fun p : S => hlocal p.1 p.2
  obtain ⟨C,hC⟩ := hS.elim_finite_subcover (fun p : S => U p ×ˢ (Ioo (a p) (b p) ×ˢ W p))
    (fun p => (hU p).prod (isOpen_Ioo.prod (hW p)))
    (fun p hp => mem_iUnion.mpr ⟨⟨p,hp⟩,hx ⟨p,hp⟩,hs ⟨p,hp⟩,hE ⟨p,hp⟩⟩)
  refine ⟨∑ p ∈ C, m p, fun x => ?_⟩
  let Z (p : S) : Set ℝ := if x ∈ U p then {s ∈ Ioo (a p) (b p) | g p x s = 0} else ∅
  have hsub : {s | ∃ E, (x,s,E) ∈ S} ⊆ ⋃ p ∈ C, Z p := by
    rintro s ⟨E,h⟩
    obtain ⟨p,hp,hx',hs',hE'⟩ := mem_iUnion₂.mp (hC h)
    refine mem_iUnion₂.mpr ⟨p,hp,?_⟩
    change s ∈ (if x ∈ U p then {s ∈ Ioo (a p) (b p) | g p x s = 0} else ∅ : Set ℝ)
    simp only [hx',ite_true]
    exact ⟨hs',hvan p x hx' s hs' E hE' h⟩
  have hcount (p : S) : (Z p).encard ≤ m p := by
    by_cases hxp : x ∈ U p
    · simpa [Z,hxp] using encard_zeros_Ioo_le_of_iteratedDeriv_ne_zero (a p) (b p) (m p) (g p x)
        (hcont p x hxp) (hnon p x hxp)
    · simp [Z,hxp]
  have hsum : (∑ p ∈ C, (Z p).encard) ≤ ∑ p ∈ C, (m p : ℕ∞) :=
    Finset.sum_le_sum fun p _ => hcount p
  exact (encard_mono hsub).trans ((C.set_encard_biUnion_le Z).trans (by simpa using hsum))

end PeriodicAcoustic
