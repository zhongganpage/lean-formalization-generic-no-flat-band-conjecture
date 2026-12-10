import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic

/-! Coordinate Cotton components of the metric inverse of a finite Fourier tensor. -/

noncomputable section

open scoped BigOperators Matrix

namespace PeriodicAcoustic.Cotton

variable {R : Type*} [CommRing R] [Algebra ℂ R]

abbrev Coordinate := Fin 3
abbrev Partial (R : Type*) [CommRing R] [Algebra ℂ R] := Coordinate → Derivation ℂ R R

/-- Coordinate Christoffel symbols for the metric (A^{-1}). -/
def christoffel (D : Partial R) (A : Matrix Coordinate Coordinate R)
    (k i j : Coordinate) : R :=
  algebraMap ℂ R (1/2) * ∑ l, A k l *
    (D i ((A⁻¹) j l) + D j ((A⁻¹) i l) - D l ((A⁻¹) i j))

def ricci (D : Partial R) (A : Matrix Coordinate Coordinate R) (i j : Coordinate) : R :=
  ∑ k, (D k (christoffel D A k i j) - D j (christoffel D A k i k) +
    ∑ l, (christoffel D A k k l * christoffel D A l i j -
      christoffel D A k j l * christoffel D A l i k))

def scalarCurvature (D : Partial R) (A : Matrix Coordinate Coordinate R) : R :=
  ∑ i, ∑ j, A i j * ricci D A i j

def schouten (D : Partial R) (A : Matrix Coordinate Coordinate R) (i j : Coordinate) : R :=
  ricci D A i j - algebraMap ℂ R (1/4) * scalarCurvature D A * (A⁻¹) i j

def covariantSchouten (D : Partial R) (A : Matrix Coordinate Coordinate R)
    (k i j : Coordinate) : R :=
  D k (schouten D A i j) - ∑ l, (christoffel D A l k i * schouten D A l j +
    christoffel D A l k j * schouten D A i l)

def cottonComponent (D : Partial R) (A : Matrix Coordinate Coordinate R)
    (i j k : Coordinate) : R :=
  covariantSchouten D A k i j - covariantSchouten D A j i k

private def cleared (S : Subalgebra ℂ R) (q : R) (n : ℕ) (x : R) : Prop :=
  x*q^n ∈ S

private theorem cleared_const (S : Subalgebra ℂ R) (q : R) (a : ℂ) :
    cleared S q 0 (algebraMap ℂ R a) := by
  simp [cleared]

private theorem cleared_mem {S : Subalgebra ℂ R} {q x : R} (h : x ∈ S) :
    cleared S q 0 x := by simpa [cleared] using h

private theorem cleared_add {S : Subalgebra ℂ R} {q x y : R} {n : ℕ}
    (hx : cleared S q n x) (hy : cleared S q n y) : cleared S q n (x+y) := by
  simpa only [cleared,add_mul] using S.add_mem hx hy

private theorem cleared_sub {S : Subalgebra ℂ R} {q x y : R} {n : ℕ}
    (hx : cleared S q n x) (hy : cleared S q n y) : cleared S q n (x-y) := by
  simpa only [cleared,sub_mul] using S.sub_mem hx hy

private theorem cleared_mul {S : Subalgebra ℂ R} {q x y : R} {n m : ℕ}
    (hx : cleared S q n x) (hy : cleared S q m y) : cleared S q (n+m) (x*y) := by
  unfold cleared
  rw [pow_add,show x*y*(q^n*q^m) = (x*q^n)*(y*q^m) by ring]
  exact S.mul_mem hx hy

private theorem cleared_sum {S : Subalgebra ℂ R} {q : R} {n : ℕ}
    {ι : Type*} (s : Finset ι) (f : ι → R) (hf : ∀ i ∈ s, cleared S q n (f i)) :
    cleared S q n (∑ i ∈ s, f i) := by
  simpa only [cleared, Finset.sum_mul] using S.sum_mem hf

private theorem cleared_succ {S : Subalgebra ℂ R} {q x : R} {n : ℕ}
    (hq : q ∈ S) (hx : cleared S q n x) : cleared S q (n+1) x := by
  simpa only [cleared, pow_succ, mul_assoc] using S.mul_mem hx hq

private theorem cleared_deriv {S : Subalgebra ℂ R} {q x : R} {n : ℕ}
    (D : Derivation ℂ R R) (hD : ∀ a ∈ S, D a ∈ S)
    (hq : q ∈ S) (hx : cleared S q n x) : cleared S q (n+1) (D x) := by
  have h : D (x*q^n)*q = (D x)*q^(n+1) + (n : R)*(x*q^n)*D q := by
    clear hx
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ q n, ← mul_assoc x, D.leibniz, smul_eq_mul, smul_eq_mul,
        add_mul, mul_assoc q, ih, pow_succ q (n+1), Nat.cast_succ]
      ring
  have hm : D (x*q^n)*q-(n:R)*(x*q^n)*D q ∈ S :=
    S.sub_mem (S.mul_mem (hD _ hx) hq) (S.mul_mem (S.mul_mem (S.natCast_mem _) hx) (hD _ hq))
  unfold cleared
  rwa [h, add_sub_cancel_right] at hm

private theorem inverse_cleared (S : Subalgebra ℂ R) (A : Matrix Coordinate Coordinate R)
    (hA : ∀ i j, A i j ∈ S) (hunit : IsUnit A.det) :
    A.det ∈ S ∧ ∀ i j, cleared S A.det 1 ((A⁻¹) i j) := by
  let A₀ : Matrix Coordinate Coordinate S := fun i j => ⟨A i j,hA i j⟩
  have hmap : S.val.mapMatrix A₀ = A := by ext i j; rfl
  have hq : A.det ∈ S := by
    have h := S.val.map_det A₀
    rw [hmap] at h
    exact h ▸ (A₀.det).property
  refine ⟨hq,fun i j => ?_⟩
  have h : A₀.adjugate.map S.val = A.adjugate := by
    change S.val.mapMatrix A₀.adjugate = A.adjugate
    rw [AlgHom.map_adjugate, hmap]
  have hm : A.adjugate i j ∈ S := by
    rw [← h]
    exact (A₀.adjugate i j).property
  have he : (A⁻¹) i j*A.det = A.adjugate i j := by
    rw [Matrix.nonsing_inv_apply A hunit, Matrix.smul_apply, smul_eq_mul,
      mul_right_comm, hunit.val_inv_mul, one_mul]
  simpa only [cleared,pow_one,he] using hm

/-- Seven determinant powers clear all derivatives and products in the
three-dimensional Cotton tensor. The coefficient algebra may be any
subalgebra stable under the three actual coordinate derivations. -/
theorem cotton_mul_det_pow_mem
    (S : Subalgebra ℂ R) (D : Partial R) (A : Matrix Coordinate Coordinate R)
    (hD : ∀ i a, a ∈ S → D i a ∈ S) (hA : ∀ i j, A i j ∈ S)
    (hunit : IsUnit A.det) (i j k : Coordinate) :
    cottonComponent D A i j k * A.det^7 ∈ S := by
  obtain ⟨hq,hg⟩ := inverse_cleared S A hA hunit
  let q := A.det
  have hd {n : ℕ} {x : R} (l : Coordinate) (hx : cleared S q n x) :
      cleared S q (n+1) (D l x) := cleared_deriv (D l) (hD l) hq hx
  have hΓ (a b c : Coordinate) : cleared S q 2 (christoffel D A a b c) := by
    unfold christoffel
    exact cleared_mul (cleared_const S q _) (cleared_sum _ _ fun l _ =>
      cleared_mul (cleared_mem (hA a l))
        (cleared_sub (cleared_add (hd b (hg c l)) (hd c (hg b l))) (hd l (hg b c))))
  have hRic (a b : Coordinate) : cleared S q 4 (ricci D A a b) := by
    unfold ricci
    apply cleared_sum
    intro l _
    apply cleared_add
    · exact cleared_succ hq (cleared_sub (hd l (hΓ l a b)) (hd b (hΓ l a l)))
    · exact cleared_sum _ _ fun m _ => cleared_sub
        (cleared_mul (hΓ l l m) (hΓ m a b)) (cleared_mul (hΓ l b m) (hΓ m a l))
  have hR : cleared S q 4 (scalarCurvature D A) := by
    unfold scalarCurvature
    exact cleared_sum _ _ fun a _ => cleared_sum _ _ fun b _ =>
      cleared_mul (cleared_mem (hA a b)) (hRic a b)
  have hS (a b : Coordinate) : cleared S q 5 (schouten D A a b) := by
    unfold schouten
    exact cleared_sub (cleared_succ hq (hRic a b))
      (cleared_mul (cleared_mul (cleared_const S q _) hR) (hg a b))
  have hCov (a b c : Coordinate) : cleared S q 7 (covariantSchouten D A a b c) := by
    unfold covariantSchouten
    exact cleared_sub (cleared_succ hq (hd a (hS b c))) (cleared_sum _ _ fun l _ =>
      cleared_add (cleared_mul (hΓ l a b) (hS l c)) (cleared_mul (hΓ l a c) (hS b l)))
  exact cleared_sub (hCov k i j) (hCov j i k)

/-- The finite numerator test is equivalent to Cotton vanishing since the
determinant of the conductivity is a unit. -/
theorem cotton_zero_iff_cleared_zero
    (D : Partial R) (A : Matrix Coordinate Coordinate R) (hunit : IsUnit A.det) :
    (∀ i j k, cottonComponent D A i j k = 0) ↔
      ∀ i j k, cottonComponent D A i j k * A.det^7 = 0 := by
  refine ⟨fun h i j k => by simp [h i j k], fun h i j k => ?_⟩
  exact (hunit.pow 7).mul_right_cancel (by simpa only [zero_mul] using h i j k)

end PeriodicAcoustic.Cotton
