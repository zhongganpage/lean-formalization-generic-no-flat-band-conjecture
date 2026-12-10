import PeriodicAcoustic.ScalarCongruence

/-! Reality and derivative parity for conjugate-symmetric Fourier data. -/

noncomputable section

open UnitAddTorus
open scoped ComplexConjugate

namespace PeriodicAcoustic

theorem scalarFourierValue_continuous (S : Finset Index) (b : Index → ℂ) :
    Continuous (scalarFourierValue S b) := by
  unfold scalarFourierValue
  fun_prop

/-- Reflection of the finite support moves conjugation from the characters to
the coefficients. `c` may equal `b` or the negative of `b`. -/
theorem scalarFourierValue_conj (S : Finset Index) (b c : Index → ℂ)
    (hS : ∀ r, -r ∈ S ↔ r ∈ S) (hbc : ∀ r ∈ S, conj (b r) = c (-r)) (x : Cell) :
    conj (scalarFourierValue S b x) = scalarFourierValue S c x := by
  classical
  simp only [scalarFourierValue, map_sum, map_mul, ← mFourier_neg]
  refine Finset.sum_bij (fun r _ => -r) (fun r hr => (hS r).mpr hr) ?_ ?_ ?_
  · intro r hr s hs h
    exact neg_injective h
  · intro r hr
    exact ⟨-r, (hS r).mpr hr, neg_neg r⟩
  · intro r hr
    rw [hbc r hr]

theorem scalarDCoeff_conj (b c : Index → ℂ) (j : Fin 3) (r : Index)
    (h : conj (b r) = c (-r)) :
    conj (scalarDCoeff b j r) = -scalarDCoeff c j (-r) := by
  simp only [scalarDCoeff, map_mul, Complex.conj_ofReal, Pi.neg_apply, Int.cast_neg,
    mul_neg, Complex.ofReal_neg, h, neg_neg]

theorem scalarFourierValue_real (S : Finset Index) (b : Index → ℂ)
    (hS : ∀ r, -r ∈ S ↔ r ∈ S) (hb : ∀ r ∈ S, conj (b r) = b (-r)) (x : Cell) :
    conj (scalarFourierValue S b x) = scalarFourierValue S b x :=
  scalarFourierValue_conj S b b hS hb x

theorem scalarFourierValue_derivative_antiReal (S : Finset Index) (b : Index → ℂ)
    (hS : ∀ r, -r ∈ S ↔ r ∈ S) (hb : ∀ r ∈ S, conj (b r) = b (-r)) (j : Fin 3) (x : Cell) :
    conj (scalarFourierValue S (scalarDCoeff b j) x) =
      -scalarFourierValue S (scalarDCoeff b j) x := by
  rw [scalarFourierValue_conj S (scalarDCoeff b j) (fun r => -scalarDCoeff b j r) hS
    (fun r hr => scalarDCoeff_conj b b j r (hb r hr))]
  simp only [scalarFourierValue, neg_mul, Finset.sum_neg_distrib]

theorem scalarFourierValue_hessian_real (S : Finset Index) (b : Index → ℂ)
    (hS : ∀ r, -r ∈ S ↔ r ∈ S) (hb : ∀ r ∈ S, conj (b r) = b (-r)) (i j : Fin 3) (x : Cell) :
    conj (scalarFourierValue S (scalarDCoeff (scalarDCoeff b j) i) x) =
      scalarFourierValue S (scalarDCoeff (scalarDCoeff b j) i) x := by
  apply scalarFourierValue_real S _ hS _ x
  intro r hr
  rw [scalarDCoeff_conj (scalarDCoeff b j) (fun n => -scalarDCoeff b j n) i r
    (scalarDCoeff_conj b b j r (hb r hr))]
  simp only [scalarDCoeff, neg_mul, neg_neg]

end PeriodicAcoustic
