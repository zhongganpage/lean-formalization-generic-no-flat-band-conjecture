import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Exact right Neumann polynomial and its last-term remainder in a
local normal-form stage. -/

open scoped BigOperators

namespace PeriodicAcoustic.Class20

/-- Right inverse polynomial used at truncation order N. -/
def rightNeumannPolynomial {A : Type*} [Ring A] (T : A) (N : ℕ) : A :=
  ∑ k ∈ Finset.range (N+1), (-T)^k

theorem one_add_mul_rightNeumannPolynomial {A : Type*} [Ring A] (T : A) (N : ℕ) :
    (1+T)*rightNeumannPolynomial T N = 1-(-T)^(N+1) := by
  induction N with
  | zero =>
    simp [rightNeumannPolynomial]
  | succ N ih =>
    rw [show rightNeumannPolynomial T (N+1) =
          rightNeumannPolynomial T N+(-T)^(N+1) by
      simp only [rightNeumannPolynomial,Finset.sum_range_succ],mul_add,ih]
    have hp : (-T)^(N+1+1) = -(T*(-T)^(N+1)) :=
      (pow_succ' (-T) (N+1)).trans (neg_mul _ _)
    rw [add_mul,one_mul,hp,sub_neg_eq_add]
    abel

/-- The last Neumann term is the only linear diagonal remainder. -/
theorem localLinear_mul_rightNeumannPolynomial {A : Type*} [Ring A]
    (diagonal high T : A) (N : ℕ) :
    (diagonal*(1+T)+high)*rightNeumannPolynomial T N =
      diagonal+high*rightNeumannPolynomial T N-diagonal*(-T)^(N+1) := by
  rw [add_mul,mul_assoc,one_add_mul_rightNeumannPolynomial,mul_sub,mul_one]
  abel

theorem norm_localLinear_neumann_remainder_le {A : Type*} [NormedRing A]
    (diagonal high T : A) (N : ℕ) :
    ‖(diagonal*(1+T)+high)*rightNeumannPolynomial T N -
        (diagonal+high*rightNeumannPolynomial T N)‖ ≤ ‖diagonal‖*‖T‖^(N+1) := by
  rw [localLinear_mul_rightNeumannPolynomial,
    show diagonal+high*rightNeumannPolynomial T N-diagonal*(-T)^(N+1)-
      (diagonal+high*rightNeumannPolynomial T N) = -(diagonal*(-T)^(N+1)) by abel,
    norm_neg]
  exact (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (by
      simpa only [norm_neg] using norm_pow_le' (-T) (Nat.succ_pos N)) (norm_nonneg _))

end PeriodicAcoustic.Class20
