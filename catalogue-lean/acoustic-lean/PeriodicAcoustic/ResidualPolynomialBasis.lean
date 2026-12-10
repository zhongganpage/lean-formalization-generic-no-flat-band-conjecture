import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Fintype.Pi

/-! Finite coefficient coordinates for three-variable polynomials of
bounded total degree. The coordinate indexing set is executable. -/

open scoped BigOperators

namespace PeriodicAcoustic

private def phasePowersEmbedding : (Fin 3 → ℕ) ↪ (Fin 3 →₀ ℕ) where
  toFun f := ⟨Finset.univ.filter fun i => f i ≠ 0, f, by simp⟩
  inj' := fun _ _ h => congrArg Finsupp.toFun h

/-- Enumerate the exponent vectors whose three powers sum to at most `D`. -/
def phaseExponents (D : ℕ) : Finset (Fin 3 →₀ ℕ) :=
  ((Fintype.piFinset fun _ : Fin 3 => Finset.range (D+1)).map phasePowersEmbedding).filter
    fun ν => (ν.sum fun _ k => k) ≤ D

theorem mem_phaseExponents {D : ℕ} {ν : Fin 3 →₀ ℕ} :
    ν ∈ phaseExponents D ↔ (ν.sum fun _ k => k) ≤ D := by
  simp only [phaseExponents, Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨Finset.mem_map.mpr ⟨ν, ?_, ?_⟩, h⟩⟩
  · rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range, Nat.lt_succ_iff]
    have hi : ν i ≤ ∑ j, ν j := Finset.single_le_sum (fun j _ => Nat.zero_le (ν j)) (Finset.mem_univ i)
    rw [Finsupp.sum_fintype ν (fun _ k => k) (fun _ => rfl)] at h
    exact hi.trans h
  · ext i
    rfl

variable {R : Type*} [CommSemiring R]

/-- Synthesize a polynomial from its finite monomial coefficients. -/
noncomputable def phasePolynomialSynthesis (D : ℕ) (a : phaseExponents D → R) : MvPolynomial (Fin 3) R :=
  ∑ ν : phaseExponents D, MvPolynomial.monomial ν.1 (a ν)

theorem phasePolynomialSynthesis_totalDegree_le (D : ℕ) (a : phaseExponents D → R) :
    (phasePolynomialSynthesis D a).totalDegree ≤ D := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro ν _
  exact (MvPolynomial.totalDegree_monomial_le ν.1 (a ν)).trans (mem_phaseExponents.mp ν.2)

/-- Coefficient extraction is the inverse of synthesis on the entire
coordinate set, and all coefficients outside it vanish. -/
theorem coeff_phasePolynomialSynthesis (D : ℕ) (a : phaseExponents D → R) (ν : Fin 3 →₀ ℕ) :
    (phasePolynomialSynthesis D a).coeff ν = if h : ν ∈ phaseExponents D then a ⟨ν,h⟩ else 0 := by
  classical
  rw [phasePolynomialSynthesis, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hν : ν ∈ phaseExponents D
  · rw [dite_eq_left hν]
    let j : phaseExponents D := ⟨ν,hν⟩
    calc
      _ = if j.1 = ν then a j else 0 := by
        apply Finset.sum_eq_single j
        · intro i _ hne
          exact ite_eq_right fun heq => hne (Subtype.ext heq)
        · simp
      _ = _ := ite_eq_left rfl
  · rw [dite_eq_right hν]
    apply Finset.sum_eq_zero
    intro i _
    have hi : i.1 ≠ ν := fun heq => hν (heq ▸ i.2)
    exact ite_eq_right hi

@[simp] theorem phasePolynomialSynthesis_coeff (D : ℕ) (a : phaseExponents D → R) (ν : phaseExponents D) :
    (phasePolynomialSynthesis D a).coeff ν.1 = a ν := by
  rw [coeff_phasePolynomialSynthesis, dite_eq_left ν.2]

theorem phasePolynomialSynthesis_coeff_reconstruct {D : ℕ} (p : MvPolynomial (Fin 3) R)
    (hp : p.totalDegree ≤ D) : phasePolynomialSynthesis D (fun ν => p.coeff ν.1) = p := by
  ext ν
  rw [coeff_phasePolynomialSynthesis]
  by_cases hν : ν ∈ phaseExponents D
  · rw [dite_eq_left hν]
  · rw [dite_eq_right hν]
    symm
    by_contra h
    exact hν (mem_phaseExponents.mpr ((MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr h)).trans hp))

end PeriodicAcoustic
