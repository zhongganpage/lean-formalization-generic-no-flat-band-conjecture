import PeriodicAcoustic.CoupledColumns
import PeriodicAcoustic.TrigWindow
import PeriodicAcoustic.WeakModeTests
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Module.Cardinality

/-! The exact dispersion relation of a constant conductivity, with no
restriction on its constant off-diagonal entries. -/

noncomputable section

open Set UnitAddTorus Polynomial
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- A constant real symmetric tensor with no nonzero Fourier frequencies. -/
def constantTensor (B : Fin 3 → Fin 3 → ℝ) (hB : ∀ i j, B i j = B j i) : TrigTensor where
  frequencies := ∅
  background := B
  amplitude := 0
  background_symm := hB
  amplitude_symm _ h := (Finset.notMem_empty _ h).elim

@[simp] theorem constantTensor_field (B : Fin 3 → Fin 3 → ℝ) (hB) (x : Cell) (i j : Fin 3) :
    (constantTensor B hB).field x i j = B i j := by
  simp [constantTensor, TrigTensor.field]

/-- The energy of a plane wave for the constant principal matrix. -/
def constantModeEnergy (B : Fin 3 → Fin 3 → ℝ) (k : Phase) (n : Index) : ℝ :=
  ∑ i, ∑ j, B i j * (momentum k n i * momentum k n j)

private theorem constantTensor_outgoing (B : Fin 3 → Fin 3 → ℝ) (hB) (n : Index) :
    (constantTensor B hB).outgoing n = {n} := by
  simp [TrigTensor.outgoing, constantTensor]

private theorem constantTensor_entry (B : Fin 3 → Fin 3 → ℝ) (hB) (k : Phase) (n : Index) :
    (constantTensor B hB).blochEntry k n n = (constantModeEnergy B k n : ℂ) := by
  simp only [TrigTensor.blochEntry, TrigTensor.coefficient, constantTensor, sub_self, ite_true,
    Finset.sum_empty, add_zero, constantModeEnergy, Complex.ofReal_sum, Complex.ofReal_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem constantTensor_mode_test (B : Fin 3 → Fin 3 → ℝ) (hB)
    (k : Phase) (n : Index) (u : FormVector k) :
    weakForm (constantTensor B hB).field (modeVector k n) u =
      (constantModeEnergy B k n : ℂ) * inner ℂ (modeVector k n).val u.val := by
  rw [weakForm_outgoing, constantTensor_outgoing, Finset.sum_singleton, constantTensor_entry,
    Complex.conj_ofReal, ← mFourierBasis_repr, HilbertBasis.repr_apply_apply]
  rfl

/-- The weak eigenvalues at a prescribed phase are exactly the constant
quadratic form evaluated on the shifted reciprocal lattice. -/
theorem constantTensor_present_iff (B : Fin 3 → Fin 3 → ℝ) (hB) (k : Phase) (E : ℝ) :
    Present (constantTensor B hB).field k E ↔ ∃ n, constantModeEnergy B k n = E := by
  constructor
  · rintro ⟨u, hu, hw⟩
    obtain ⟨n, hn⟩ : ∃ n : Index, mFourierBasis.repr u.val n ≠ 0 := by
      by_contra! hz
      apply hu
      apply mFourierBasis.repr.injective
      rw [map_zero]
      exact lp.ext (funext hz)
    have h := hw (modeVector k n)
    rw [constantTensor_mode_test] at h
    change _ * inner ℂ (mFourierBasis n) u.val = _ * inner ℂ (mFourierBasis n) u.val at h
    rw [← HilbertBasis.repr_apply_apply] at h
    exact ⟨n, Complex.ofReal_injective (mul_right_cancel₀ hn h)⟩
  · rintro ⟨n, rfl⟩
    refine ⟨modeVector k n, mFourierBasis.orthonormal.ne_zero n,
      weak_equation_of_mode_tests (constantTensor B hB).boundedField _ _ ?_⟩
    intro m
    rw [constantTensor_mode_test]
    by_cases hm : m = n
    · simp [hm]
    · have hz := (orthonormal_iff_ite.mp mFourierBasis.orthonormal m n)
      change _ * inner ℂ (mFourierBasis m) (mFourierBasis n) =
        _ * inner ℂ (mFourierBasis m) (mFourierBasis n)
      rw [hz, ite_eq_right hm, mul_zero, mul_zero]

/-- The polynomial whose roots are the axial phases giving energy E
in a prescribed Fourier mode. -/
private def axialPolynomial (B : Fin 3 → Fin 3 → ℝ) (q : Phase) (E : ℝ) (n : Index) :
    ℝ[X] :=
  let base := momentum (Function.update q 0 0) n
  let b := ∑ j, (B 0 j + B j 0) * base j
  Polynomial.C (B 0 0) * X ^ 2 + Polynomial.C b * X +
    Polynomial.C (constantModeEnergy B (Function.update q 0 0) n - E)

private theorem eval_axialPolynomial (B : Fin 3 → Fin 3 → ℝ) (q : Phase) (E : ℝ)
    (n : Index) (t : ℝ) :
    (axialPolynomial B q E n).eval t =
      constantModeEnergy B (Function.update q 0 t) n - E := by
  simp [axialPolynomial, constantModeEnergy, momentum, Fin.sum_univ_three]
  ring

/-- With positive first diagonal entry, the phase values on any fixed axial
line that admit a given weak eigenvalue form a countable set. -/
theorem constantTensor_slice_countable (B : Fin 3 → Fin 3 → ℝ) (hB)
    (h00 : 0 < B 0 0) (q : Phase) (E : ℝ) :
    {t : ℝ | Present (constantTensor B hB).field (Function.update q 0 t) E}.Countable := by
  let p := axialPolynomial B q E
  have hnon (n : Index) : p n ≠ 0 := by
    intro hz
    have hc : (p n).coeff 2 = B 0 0 := by
      simp [p, axialPolynomial, Polynomial.coeff_add]
    rw [hz, Polynomial.coeff_zero] at hc
    exact h00.ne' hc.symm
  apply (Set.countable_iUnion (fun n => (Polynomial.finite_setOfPred_isRoot (hnon n)).countable)).mono
  intro t ht
  obtain ⟨n, hn⟩ := (constantTensor_present_iff B hB _ E).mp ht
  exact Set.mem_iUnion.mpr ⟨n, show (p n).eval t = 0 from by rw [eval_axialPolynomial, hn, sub_self]⟩

theorem constantTensor_omitted_in_open (B : Fin 3 → Fin 3 → ℝ) (hB) (h00 : 0 < B 0 0)
    (E : ℝ) (U : Set Phase) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ k ∈ U, ¬ Present (constantTensor B hB).field k E := by
  obtain ⟨q, hq⟩ := hne
  let f : ℝ → Phase := fun t => Function.update q 0 t
  have hc : Continuous f := continuous_const.update 0 continuous_id
  have hm : q 0 ∈ f ⁻¹' U := by simpa [f] using hq
  obtain ⟨t, ht, hex⟩ := dense_iff_inter_open.mp
    ((constantTensor_slice_countable B hB h00 q E).dense_compl ℝ)
    (f ⁻¹' U) (hU.preimage hc) ⟨_, hm⟩
  exact ⟨f t, ht, hex⟩

theorem constantTensor_noFlatOn_univ (B : Fin 3 → Fin 3 → ℝ) (hB)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic (constantTensor B hB).field a) :
    NoFlatOn (constantTensor B hB).field Set.univ := by
  let v : Fin 3 → ℝ := fun j => if j = 0 then 1 else 0
  have hb : a ≤ B 0 0 := by
    simpa [v, Fin.sum_univ_three, show (1 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 0 by decide] using hell 0 v
  intro E _
  obtain ⟨k, _, h⟩ := constantTensor_omitted_in_open B hB (ha.trans_le hb) E
    Set.univ isOpen_univ Set.univ_nonempty
  exact ⟨k, h⟩

end PeriodicAcoustic
