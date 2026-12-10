import PeriodicAcoustic.CoupledColumns
import PeriodicAcoustic.ScaledEntries
import PeriodicAcoustic.WeakModeTests
import PeriodicAcoustic.TrigWindow

/-! A finite Fourier cutoff identity and its uniform energy bound. Only rows
at which the cutoff is nonzero need satisfy the localized eigen-equation. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

theorem TrigTensor.coefficient_symmetric (A : TrigTensor) (h : Index) (i j : Fin 3) :
    A.coefficient h i j = A.coefficient h j i := by
  unfold TrigTensor.coefficient
  rw [A.background_symm i j]
  congr 1
  exact Finset.sum_congr rfl fun g hg => by rw [A.amplitude_symm g hg i j]

private theorem entry_hermitian (A : TrigTensor) (p : Index → Fin 3 → ℝ) (m n : Index) :
    (∑ i, ∑ j, (p m i : ℂ) * A.coefficient (m - n) i j * (p n j : ℂ)) =
      conj (∑ i, ∑ j, (p n i : ℂ) * A.coefficient (n - m) i j * (p m j : ℂ)) := by
  simp only [map_sum, map_mul, Complex.conj_ofReal]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [← A.coefficient_neg, neg_sub, A.coefficient_symmetric (m - n) i j]
  ring

theorem TrigTensor.normalizedEntry_hermitian (A : TrigTensor) (q : Phase) (m n : Index) :
    A.normalizedEntry q m n = conj (A.normalizedEntry q n m) :=
  entry_hermitian A (normalizedMomentum q) m n

theorem TrigTensor.blochEntry_hermitian (A : TrigTensor) (k : Phase) (m n : Index) :
    A.blochEntry k m n = conj (A.blochEntry k n m) :=
  entry_hermitian A (momentum k) m n

theorem TrigTensor.normalizedEntry_zero_outside (A : TrigTensor) (q : Phase) {m n : Index}
    (hm : m ∉ A.outgoing n) : A.normalizedEntry q m n = 0 := by
  have h := shifted_blochEntry_zero_outside A (physicalPhase q) 0 hm
  simp only [Complex.ofReal_zero, ite_self, sub_zero, TrigTensor.blochEntry,
    A.physical_entry_eq_scaled] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast
    (show (4 * Real.pi ^ 2 : ℝ) ≠ 0 by positivity))

/-- An outgoing column annihilator supplies the usual row equation on any
finite set containing every neighbor of the tested index. -/
theorem TrigTensor.local_row_of_annihilator (A : TrigTensor) (q : Phase) (s : ℝ)
    (c : Index → ℂ) (hnull : ∀ n, ∑ m ∈ A.outgoing n,
      conj (A.normalizedEntry q m n - (if m = n then (s : ℂ) else 0)) * c m = 0)
    (S : Finset Index) (n : Index) (hS : A.outgoing n ⊆ S) :
    ∑ m ∈ S, A.normalizedEntry q n m * c m = (s : ℂ) * c n := by
  classical
  have hn : n ∈ A.outgoing n := Finset.mem_insert_self _ _
  have hl := hnull n
  simp only [map_sub, sub_mul, Finset.sum_sub_distrib, sub_eq_zero] at hl
  simp only [apply_ite, Complex.conj_ofReal, map_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', ite_eq_left hn] at hl
  rw [← Finset.sum_subset hS (f := fun m => A.normalizedEntry q n m * c m)]
  · simpa only [← A.normalizedEntry_hermitian] using hl
  · intro m _ hm
    rw [A.normalizedEntry_hermitian q n m, A.normalizedEntry_zero_outside q hm, map_zero, zero_mul]

namespace FourierCutoff

variable {ι : Type*}

/-- Real part of a single term in the quadratic form of a Hermitian matrix. -/
def formEntry (H : ι → ι → ℂ) (c : ι → ℂ) (m n : ι) : ℝ :=
  (conj (c m) * (H m n * c n)).re

private theorem formEntry_symm {H : ι → ι → ℂ} (c : ι → ℂ)
    (hH : ∀ m n, H m n = conj (H n m)) (m n : ι) :
    formEntry H c m n = formEntry H c n m := by
  unfold formEntry
  rw [← Complex.conj_re (conj (c n) * (H n m * c m))]
  simp only [map_mul, Complex.conj_conj, ← hH m n]
  congr 1
  ring

/-- How much of the full Fourier quadratic form the cutoff retains. -/
def energy (S : Finset ι) (H : ι → ι → ℂ) (c : ι → ℂ) (χ : ι → ℝ) : ℝ :=
  ∑ m ∈ S, ∑ n ∈ S, χ m * χ n * formEntry H c m n

/-- The sign is that of the quadratic form minus the tested eigen-equation.
The squared cutoff difference is essential for quadratic-growth Fourier entries. -/
theorem double_commutator (S : Finset ι) (H : ι → ι → ℂ) (c : ι → ℂ) (χ : ι → ℝ)
    (hH : ∀ m n, H m n = conj (H n m)) :
    2 * energy S H c χ -
      2 * (∑ m ∈ S, ∑ n ∈ S, χ m ^ 2 * formEntry H c m n) =
      ∑ m ∈ S, ∑ n ∈ S, -((χ m - χ n)^2) * formEntry H c m n := by
  have hswap : (∑ m ∈ S, ∑ n ∈ S, χ m ^ 2 * formEntry H c m n) =
      ∑ m ∈ S, ∑ n ∈ S, χ n ^ 2 * formEntry H c m n := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => by
      rw [formEntry_symm c hH m n]
  rw [two_mul (∑ m ∈ S, ∑ n ∈ S, χ m ^ 2 * formEntry H c m n)]
  unfold energy
  conv_lhs => rhs; rhs; rw [hswap]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by ring

private theorem row_test (S : Finset ι) (H : ι → ι → ℂ) (c : ι → ℂ) (χ : ι → ℝ)
    (E : ℝ) (hrow : ∀ m ∈ S, χ m ≠ 0 → ∑ n ∈ S, H m n * c n = (E : ℂ) * c m) :
    (∑ m ∈ S, ∑ n ∈ S, χ m ^ 2 * formEntry H c m n) =
      E * ∑ m ∈ S, χ m ^ 2 * ‖c m‖ ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  by_cases hz : χ m = 0
  · simp [hz]
  rw [← Finset.mul_sum]
  change χ m ^ 2 * (∑ n ∈ S, (conj (c m) * (H m n * c n)).re) = _
  rw [← Complex.re_sum, ← Finset.mul_sum, hrow m hm hz]
  have h : conj (c m) * ((E : ℂ) * c m) = (E : ℂ) * (‖c m‖ ^ 2 : ℝ) := by
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
    ring
  rw [h, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

theorem double_commutator_of_rows (S : Finset ι) (H : ι → ι → ℂ) (c : ι → ℂ)
    (χ : ι → ℝ) (E : ℝ) (hH : ∀ m n, H m n = conj (H n m))
    (hrow : ∀ m ∈ S, χ m ≠ 0 → ∑ n ∈ S, H m n * c n = (E : ℂ) * c m) :
    2 * energy S H c χ - 2 * (E * ∑ m ∈ S, χ m ^ 2 * ‖c m‖ ^ 2) =
      ∑ m ∈ S, ∑ n ∈ S, -((χ m - χ n)^2) * formEntry H c m n := by
  rw [← row_test S H c χ E hrow]
  exact double_commutator S H c χ hH

private theorem neg_formEntry_le (H : ι → ι → ℂ) (c : ι → ℂ) (m n : ι) :
    - formEntry H c m n ≤ ‖H m n‖ * (‖c m‖ ^ 2 + ‖c n‖ ^ 2) / 2 := by
  have h := (neg_le_abs (formEntry H c m n)).trans
    (Complex.abs_re_le_norm (conj (c m) * (H m n * c n)))
  simp only [norm_mul, Complex.norm_conj] at h
  have h2 := mul_nonneg (norm_nonneg (H m n)) (sq_nonneg (‖c m‖ - ‖c n‖))
  linarith [show ‖H m n‖ * (‖c m‖ - ‖c n‖)^2 =
    ‖H m n‖ * (‖c m‖^2 + ‖c n‖^2) - 2 * (‖c m‖ * (‖H m n‖ * ‖c n‖)) by ring]

/-- A bound on every column sum of the weighted kernel gives a cutoff energy
bound independent of the cardinality of the truncating set. -/
theorem energy_le_of_column_bound (S : Finset ι) (H : ι → ι → ℂ) (c : ι → ℂ)
    (χ : ι → ℝ) (E C : ℝ) (hH : ∀ m n, H m n = conj (H n m))
    (hrow : ∀ m ∈ S, χ m ≠ 0 → ∑ n ∈ S, H m n * c n = (E : ℂ) * c m)
    (hcol : ∀ n ∈ S, ∑ m ∈ S, ‖H m n‖ * (χ m - χ n)^2 ≤ C) :
    energy S H c χ ≤ E * (∑ m ∈ S, χ m ^ 2 * ‖c m‖ ^ 2) +
      (C / 2) * ∑ m ∈ S, ‖c m‖ ^ 2 := by
  let W (m n : ι) := ‖H m n‖ * (χ m - χ n)^2
  have hsymm (m n) : W m n = W n m := by
    dsimp only [W]
    rw [hH m n, Complex.norm_conj]
    ring
  have hmass : (∑ m ∈ S, ∑ n ∈ S, W m n * ‖c n‖^2) ≤ C * ∑ n ∈ S, ‖c n‖^2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hcol n hn) (sq_nonneg _)
  have hmass' : (∑ m ∈ S, ∑ n ∈ S, W m n * ‖c m‖^2) ≤ C * ∑ n ∈ S, ‖c n‖^2 := by
    rw [Finset.sum_comm]
    apply le_trans _ hmass
    exact le_of_eq (Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => by rw [hsymm m n])
  have hc := double_commutator_of_rows S H c χ E hH hrow
  have hb : (∑ m ∈ S, ∑ n ∈ S, -((χ m - χ n)^2) * formEntry H c m n) ≤
      ((∑ m ∈ S, ∑ n ∈ S, W m n * ‖c m‖^2) + (∑ m ∈ S, ∑ n ∈ S, W m n * ‖c n‖^2)) / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro m _
    apply Finset.sum_le_sum
    intro n _
    have he := mul_le_mul_of_nonneg_left (neg_formEntry_le H c m n) (sq_nonneg (χ m - χ n))
    dsimp only [W]
    linarith
  linarith

end FourierCutoff

private def finiteFormVector (k : Phase) (S : Finset Index) (d : Index → ℂ) : FormVector k where
  val := fourierPolynomial S d
  grad j := fourierPolynomial S (fun n => (momentum k n j : ℂ) * d n)
  grad_coeff j n := by
    by_cases h : n ∈ S <;> simp [fourierCoeff_polynomial, h]

private theorem finite_coeff (k : Phase) (S : Finset Index) (d : Index → ℂ) (n : Index) :
    mFourierCoeff (finiteFormVector k S d).val n = if n ∈ S then d n else 0 :=
  fourierCoeff_polynomial S d n

private theorem polynomial_matrix_row (A : TrigTensor) (k : Phase) (S : Finset Index)
    (d : Index → ℂ) (n : Index) :
    weakForm A.field (modeVector k n) (finiteFormVector k S d) =
      ∑ m ∈ S, A.blochEntry k n m * d m := by
  classical
  rw [weakForm_outgoing]
  simp only [finite_coeff, ← A.blochEntry_hermitian, mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  have heq : (A.outgoing n).filter (· ∈ S) = S ∩ A.outgoing n := by ext; simp [and_comm]
  rw [heq]
  apply Finset.sum_subset Finset.inter_subset_left
  intro m hm hno
  simp only [Finset.mem_inter, hm, true_and] at hno
  have hz := shifted_blochEntry_zero_outside A k 0 hno
  simp only [Complex.ofReal_zero, ite_self, sub_zero] at hz
  rw [A.blochEntry_hermitian k n m, hz, map_zero, zero_mul]

/-- Coercivity of the actual periodic tensor bounds the finite matrix form.
The left side uses physical momentum and the right side normalized entries. -/
theorem TrigTensor.finite_cutoff_floor (A : TrigTensor) (q : Phase) (S : Finset Index)
    (c : Index → ℂ) (χ : Index → ℝ) {a : ℝ} (hell : RealElliptic A.field a) :
    a * (∑ n ∈ S, modeWeight (physicalPhase q) n * (χ n)^2 * ‖c n‖^2) ≤
      (4 * Real.pi^2) * FourierCutoff.energy S (A.normalizedEntry q) c χ := by
  classical
  let k := physicalPhase q
  let d (n : Index) := (χ n : ℂ) * c n
  let f := finiteFormVector k S d
  have hs : ∀ n ∉ S, mFourierCoeff f.val n = 0 := fun n hn => by
    simp [f, finite_coeff, hn]
  have hsin (n) (hn : n ∈ S) : mFourierCoeff f.val n = d n := by
    simp [f, finite_coeff, hn]
  have hkin : kinetic k (mFourierCoeff f.val) =
      ∑ n ∈ S, modeWeight k n * (χ n)^2 * ‖c n‖^2 := by
    unfold kinetic
    rw [tsum_eq_sum (s := S) (fun n hn => by simp [hs n hn])]
    exact Finset.sum_congr rfl fun n hn => by
      simp [hsin n hn, d, mul_pow, mul_assoc]
  have hscale (n m) : A.blochEntry k n m =
      ((4 * Real.pi^2 : ℝ) : ℂ) * A.normalizedEntry q n m := A.physical_entry_eq_scaled q n m
  have hf := weakForm_floor A.boundedField hell f
  rw [hkin, weakForm_eq_sum_of_fourier_support A.boundedField f f S hs] at hf
  apply hf.trans_eq
  simp only [FourierCutoff.energy, Complex.re_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [hsin m hm, polynomial_matrix_row A k S d m, Finset.mul_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro n _
  have heq : conj (d m) * (A.blochEntry k m n * d n) =
      (((4 * Real.pi^2) * (χ m * χ n) : ℝ) : ℂ) *
        (conj (c m) * (A.normalizedEntry q m n * c n)) := by
    simp only [d, hscale, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  rw [heq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  unfold FourierCutoff.formEntry
  ring

end PeriodicAcoustic
