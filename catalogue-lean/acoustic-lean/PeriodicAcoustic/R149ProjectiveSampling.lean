import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! The affine and infinite projective probes for the compressed moments. -/

noncomputable section

open Polynomial
open scoped BigOperators

namespace PeriodicAcoustic.Remark149

private theorem polynomial_zero_of_probes {n : ℕ} (p : ℂ[X]) (hn : p.natDegree ≤ n)
    (S : Finset ℝ) (infinity : Bool) (hc : n < S.card + if infinity then 1 else 0)
    (hzero : ∀ s ∈ S, p.eval (s : ℂ) = 0) (htop : infinity = true → p.coeff n = 0) :
    p = 0 := by
  classical
  by_contra hp
  let e : ℝ ↪ ℂ := ⟨Complex.ofReal, Complex.ofReal_injective⟩
  have hsub : S.map e ⊆ p.roots.toFinset := by
    intro s hs
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hs
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot]
    exact hzero r hr
  have hcard : S.card ≤ p.natDegree := by
    simpa only [Finset.card_map] using (Finset.card_le_card hsub).trans
      (p.roots.toFinset_card_le.trans (Polynomial.card_roots' p))
  cases infinity
  · simp at hc
    omega
  · have hlt : p.natDegree < n := by
      apply lt_of_le_of_ne hn
      intro he
      exact (Polynomial.leadingCoeff_ne_zero.mpr hp) (by
        rw [Polynomial.leadingCoeff, he, htop rfl])
    simp at hc
    omega

private structure ProjectivePolynomial (n : ℕ) (p : ℂ[X]) (f : ℝ → ℝ → ℂ) : Prop where
  degree : p.natDegree ≤ n
  affine : ∀ x y : ℝ, y ≠ 0 → f x y = (y : ℂ)^n * p.eval ((x/y : ℝ) : ℂ)
  top : ∀ x : ℝ, f x 0 = (x : ℂ)^n * p.coeff n

private theorem ProjectivePolynomial.mul {m n : ℕ} {p q : ℂ[X]} {f g : ℝ → ℝ → ℂ}
    (hp : ProjectivePolynomial m p f) (hq : ProjectivePolynomial n q g) :
    ProjectivePolynomial (m+n) (p*q) (fun x y => f x y * g x y) := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add hp.degree hq.degree), ?_, ?_⟩
  · intro x y hy
    rw [hp.affine x y hy, hq.affine x y hy, eval_mul, pow_add]
    ring
  · intro x
    rw [hp.top x, hq.top x, coeff_mul_add_eq_of_natDegree_le hp.degree hq.degree, pow_add]
    ring

private theorem ProjectivePolynomial.sum {ι : Type*} (s : Finset ι) (n : ℕ)
    (p : ι → ℂ[X]) (f : ι → ℝ → ℝ → ℂ)
    (h : ∀ i ∈ s, ProjectivePolynomial n (p i) (f i)) :
    ProjectivePolynomial n (∑ i ∈ s, p i) (fun x y => ∑ i ∈ s, f i x y) := by
  refine ⟨natDegree_sum_le_of_forall_le s p (fun i hi => (h i hi).degree), ?_, ?_⟩
  · intro x y hy
    rw [eval_finsetSum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => (h i hi).affine x y hy
  · intro x
    rw [finsetSum_coeff, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => (h i hi).top x

private theorem constantProjective (c : ℂ) : ProjectivePolynomial 0 (C c) (fun _ _ => c) := by
  constructor <;> simp

private def linearPolynomial (a b : ℂ) : ℂ[X] := C a * X + C b

private theorem linearProjective (a b : ℂ) :
    ProjectivePolynomial 1 (linearPolynomial a b) (fun x y => (x : ℂ)*a+(y : ℂ)*b) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold linearPolynomial
    exact (natDegree_add_le_of_le (m := 1) (n := 0)
      (natDegree_mul_le.trans (by simp)) (by simp)).trans (by decide)
  · intro x y hy
    have hy' : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy
    simp only [linearPolynomial, pow_one, eval_add, eval_mul, eval_C, eval_X,
      Complex.ofReal_div]
    field_simp
  · intro x
    simp [linearPolynomial]

private theorem ProjectivePolynomial.zero_of_probes {n : ℕ} {p : ℂ[X]} {f : ℝ → ℝ → ℂ}
    (hp : ProjectivePolynomial n p f) (S : Finset ℝ) (infinity : Bool)
    (hc : n < S.card + if infinity then 1 else 0)
    (hzero : ∀ s ∈ S, f s 1 = 0) (htop : infinity = true → f 1 0 = 0) :
    ∀ x y, f x y = 0 := by
  have hp0 := polynomial_zero_of_probes p hp.degree S infinity hc
    (fun s hs => by simpa using (hp.affine s 1 one_ne_zero).symm.trans (hzero s hs))
    (fun hi => by simpa using (hp.top 1).symm.trans (htop hi))
  intro x y
  by_cases hy : y = 0
  · simp [hy, hp.top, hp0]
  · simp [hp.affine x y hy, hp0]

variable {ι : Type*} [Fintype ι]

private def cyclicVector (S₁ S₂ : Matrix ι ι ℂ) (ξ₁ ξ₂ : ι → ℂ) (x y : ℝ) :
    ℕ → ι → ℂ
  | 0 => fun i => (x : ℂ)*ξ₁ i+(y : ℂ)*ξ₂ i
  | n+1 => fun i => ∑ k, ((x : ℂ)*S₁ i k+(y : ℂ)*S₂ i k) *
      cyclicVector S₁ S₂ ξ₁ ξ₂ x y n k

private def polynomialVector (S₁ S₂ : Matrix ι ι ℂ) (ξ₁ ξ₂ : ι → ℂ) : ℕ → ι → ℂ[X]
  | 0 => fun i => linearPolynomial (ξ₁ i) (ξ₂ i)
  | n+1 => fun i => ∑ k, linearPolynomial (S₁ i k) (S₂ i k) *
      polynomialVector S₁ S₂ ξ₁ ξ₂ n k

private theorem vectorProjective (S₁ S₂ : Matrix ι ι ℂ) (ξ₁ ξ₂ : ι → ℂ) (n : ℕ) (i : ι) :
    ProjectivePolynomial (n+1) (polynomialVector S₁ S₂ ξ₁ ξ₂ n i)
      (fun x y => cyclicVector S₁ S₂ ξ₁ ξ₂ x y n i) := by
  induction n generalizing i with
  | zero => exact linearProjective _ _
  | succ n ih =>
    rw [show n+1+1 = 1+(n+1) by omega]
    exact ProjectivePolynomial.sum Finset.univ _ _ _ fun k _ =>
      (linearProjective _ _).mul (ih k)

/-- The homogeneous moment of degree `n+2` in the two complementary directions. -/
def projectiveCyclicMoment (J S₁ S₂ : Matrix ι ι ℂ) (ξ₁ ξ₂ : ι → ℂ)
    (n : ℕ) (x y : ℝ) : ℂ :=
  ∑ i, ∑ k, ((x : ℂ)*star (ξ₁ i)+(y : ℂ)*star (ξ₂ i)) *
    (J i k * cyclicVector S₁ S₂ ξ₁ ξ₂ x y n k)

/-- The projective coordinates evaluate the usual row-vector cyclic moment. -/
theorem projectiveCyclicMoment_eq_matrix [DecidableEq ι] (J S₁ S₂ : Matrix ι ι ℂ) (ξ₁ ξ₂ : ι → ℂ)
    (n : ℕ) (x y : ℝ) :
    let S := (x : ℂ) • S₁ + (y : ℂ) • S₂
    let ξ := (x : ℂ) • ξ₁ + (y : ℂ) • ξ₂
    projectiveCyclicMoment J S₁ S₂ ξ₁ ξ₂ n x y =
      dotProduct (star ξ) (J.mulVec ((S^n).mulVec ξ)) := by
  classical
  dsimp only
  let S := (x : ℂ) • S₁ + (y : ℂ) • S₂
  let ξ := (x : ℂ) • ξ₁ + (y : ℂ) • ξ₂
  have hvec (m : ℕ) : cyclicVector S₁ S₂ ξ₁ ξ₂ x y m = (S^m).mulVec ξ := by
    induction m with
    | zero =>
      rw [pow_zero, Matrix.one_mulVec]
      funext i
      rfl
    | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ← ih]
      rfl
  change _ = dotProduct (star ξ) (J.mulVec ((S^n).mulVec ξ))
  rw [← hvec n]
  simp only [projectiveCyclicMoment, dotProduct, Matrix.mulVec, ξ, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Pi.star_apply, star_add, star_mul, Complex.star_def, Complex.conj_ofReal,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem momentProjective (J S₁ S₂ : Matrix ι ι ℂ) (ξ₁ ξ₂ : ι → ℂ) (n : ℕ) :
    ∃ p, ProjectivePolynomial (n+2) p (projectiveCyclicMoment J S₁ S₂ ξ₁ ξ₂ n) := by
  refine ⟨∑ i, ∑ k, linearPolynomial (star (ξ₁ i)) (star (ξ₂ i)) *
    (C (J i k) * polynomialVector S₁ S₂ ξ₁ ξ₂ n k), ?_⟩
  rw [show n+2 = 1+(0+(n+1)) by omega]
  exact ProjectivePolynomial.sum Finset.univ _ _ _ fun i _ =>
    ProjectivePolynomial.sum Finset.univ _ _ _ fun k _ =>
      (linearProjective _ _).mul ((constantProjective _).mul (vectorProjective S₁ S₂ ξ₁ ξ₂ n k))

theorem cyclicMoments_zero_of_projective_probes (J S₁ S₂ : Matrix ι ι ℂ) (ξ₁ ξ₂ : ι → ℂ)
    (κ : ℕ) (S : Finset ℝ) (infinity : Bool)
    (hc : 2*κ+3 ≤ S.card + if infinity then 1 else 0)
    (hzero : ∀ n ≤ 2*κ, ∀ s ∈ S, projectiveCyclicMoment J S₁ S₂ ξ₁ ξ₂ n s 1 = 0)
    (htop : infinity = true → ∀ n ≤ 2*κ, projectiveCyclicMoment J S₁ S₂ ξ₁ ξ₂ n 1 0 = 0) :
    ∀ n ≤ 2*κ, ∀ x y, projectiveCyclicMoment J S₁ S₂ ξ₁ ξ₂ n x y = 0 := by
  intro n hn
  obtain ⟨p, hp⟩ := momentProjective J S₁ S₂ ξ₁ ξ₂ n
  exact hp.zero_of_probes S infinity (by omega) (hzero n hn) fun h => htop h n hn

theorem diagonal_zero_of_projective_probes (a b : ℂ) (S : Finset ℝ) (infinity : Bool)
    (hc : 2 ≤ S.card + if infinity then 1 else 0)
    (hzero : ∀ s ∈ S, (s : ℂ)*a+b = 0)
    (htop : infinity = true → a = 0) :
    ∀ x y : ℝ, (x : ℂ)*a+(y : ℂ)*b = 0 :=
  (linearProjective a b).zero_of_probes S infinity hc
    (fun s hs => by simpa using hzero s hs) (fun hi => by simpa using htop hi)

end PeriodicAcoustic.Remark149
