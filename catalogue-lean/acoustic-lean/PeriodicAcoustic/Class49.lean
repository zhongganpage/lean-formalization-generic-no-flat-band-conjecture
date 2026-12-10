import PeriodicAcoustic.TrigWindow
import PeriodicAcoustic.MatrixElement
import PeriodicAcoustic.IntegralDirection
import Mathlib.LinearAlgebra.Matrix.Notation

/-! The original Class 49 tensor, in the coordinate order (t,y₁,y₂). The
numerators below reproduce the transverse/axial table in Class49-certificate.ps1,
with a common denominator of 200. Energies used by its panel table are E/(4π²). -/

noncomputable section

open UnitAddTorus MeasureTheory
open scoped BigOperators

namespace PeriodicAcoustic.Class49

attribute [local instance] circleHaarMeasureSpace

def g (t x y : ℤ) : Index := ![t,x,y]

def freq : Fin 9 → Index :=
  ![g 0 1 0, g 0 1 1, g 1 1 0, g 1 0 0, g 1 2 0, g 1 1 1, g 1 0 1, g 1 2 1, g 2 0 1]

private def emb : Fin 9 ↪ Index := ⟨freq, by decide +kernel⟩

def frequencies : Finset Index := Finset.univ.map emb

def weight (j : Fin 9) : ℂ :=
  ⟨(![-60,-5,30,-15,-15,0,0,0,98] j : ℝ)/200,
    (![0,0,0,0,0,-20,10,10,0] j : ℝ)/200⟩

def amplitude (q : Index) : ℂ :=
  if h : ∃ j, freq j = q then weight h.choose else 0

@[simp] theorem amplitude_freq (j : Fin 9) : amplitude (freq j) = weight j := by
  have h : ∃ i, freq i = freq j := ⟨j, rfl⟩
  exact (dite_eq_left h).trans (congrArg weight (emb.injective h.choose_spec))

def tensor : TrigTensor where
  frequencies := frequencies
  background i j := if i = j then (if i = 0 then 33/20 else 1) else 0
  amplitude q i j := if i = 0 ∧ j = 0 then amplitude q else 0
  background_symm i j := by by_cases h : i = j <;> simp [h, Ne.symm]
  amplitude_symm _ _ i j := by simp [and_comm]

def cosine (q : Index) (x : Cell) := (mFourier q x).re
def sine (q : Index) (x : Cell) := (mFourier q x).im

/-- The factorized Class 49 coefficient, with cosine and sine expressed as
the real and imaginary parts of the torus character. -/
def alpha (x : Cell) : ℝ :=
  let h := 1 - cosine (g 0 1 0) x
  let H := 1 - cosine (g 0 1 1) x
  1 + 3/5*h + 1/20*H + 49/50*cosine (g 2 0 1) x +
    h * (3/10*cosine (g 1 1 0) x + 1/5*sine (g 1 1 1) x)

private theorem expanded (x : Cell) :
    tensor.field x 0 0 = 33/20 + ∑ j : Fin 9, 2 * (weight j * mFourier (freq j) x).re := by
  simp [TrigTensor.field, tensor, frequencies, emb, Finset.sum_map]

private theorem shift_cos (b a : Index) (x : Cell) :
    cosine (b - a) x + cosine (b + a) x = 2 * cosine b x * cosine a x := by
  simp only [cosine, sub_eq_add_neg, mFourier_add, mFourier_neg, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  ring

private theorem shift_sin (b a : Index) (x : Cell) :
    sine (b - a) x + sine (b + a) x = 2 * sine b x * cosine a x := by
  simp only [sine, cosine, sub_eq_add_neg, mFourier_add, mFourier_neg, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

/-- The finite numerical input and the original factored formula agree pointwise. -/
theorem field_axial (x : Cell) : tensor.field x 0 0 = alpha x := by
  have hc := shift_cos (g 1 1 0) (g 0 1 0) x
  have hs := shift_sin (g 1 1 1) (g 0 1 0) x
  rw [show g 1 1 0 - g 0 1 0 = g 1 0 0 by decide +kernel,
    show g 1 1 0 + g 0 1 0 = g 1 2 0 by decide +kernel] at hc
  rw [show g 1 1 1 - g 0 1 0 = g 1 0 1 by decide +kernel,
    show g 1 1 1 + g 0 1 0 = g 1 2 1 by decide +kernel] at hs
  rw [expanded]
  simp only [alpha, cosine, sine] at hc hs ⊢
  norm_num [Fin.sum_univ_succ, weight, freq, Complex.mul_re]
  linarith only [hc, hs]

theorem field_eq (x : Cell) (i j : Fin 3) :
    tensor.field x i j = if i = j then (if i = 0 then alpha x else 1) else 0 := by
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · subst i; subst j; simpa using field_axial x
  · subst i
    simp [TrigTensor.field, tensor, hj, Ne.symm hj]
  · simp [TrigTensor.field, tensor, hi]
  · simp [TrigTensor.field, tensor, hi]

private theorem char_bounds (q : Index) (x : Cell) :
    |cosine q x| ≤ 1 ∧ |sine q x| ≤ 1 := by
  have hn := ((mFourier q).norm_coe_le_norm x).trans_eq (mFourier_norm (n := q))
  exact ⟨(Complex.abs_re_le_norm _).trans hn, (Complex.abs_im_le_norm _).trans hn⟩

/-- Pointwise lower bound retaining the two nonnegative transverse terms. -/
theorem alpha_floor (x : Cell) :
    1/50 + (1 - cosine (g 0 1 0) x)/10 + (1 - cosine (g 0 1 1) x)/20 ≤ alpha x := by
  have h := (abs_le.mp (char_bounds (g 0 1 0) x).1).2
  have h2 := (abs_le.mp (char_bounds (g 2 0 1) x).1).1
  have h3 := (abs_le.mp (char_bounds (g 1 1 0) x).1).1
  have h4 := (abs_le.mp (char_bounds (g 1 1 1) x).2).1
  have hr : -(1/2 : ℝ) ≤ 3/10 * cosine (g 1 1 0) x + 1/5 * sine (g 1 1 1) x := by
    linarith
  unfold alpha
  nlinarith only [h2, mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr h)]

theorem elliptic : RealElliptic tensor.field (1/50) := by
  intro x v
  have h1 := (abs_le.mp (char_bounds (g 0 1 0) x).1).2
  have h2 := (abs_le.mp (char_bounds (g 0 1 1) x).1).2
  have hf : 1/50 ≤ alpha x := by linarith [alpha_floor x]
  simp only [field_eq, Fin.sum_univ_three]
  norm_num [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  nlinarith only [mul_le_mul_of_nonneg_right hf (sq_nonneg (v 0)), sq_nonneg (v 1), sq_nonneg (v 2)]

/-- The stored frequencies already span all three real directions. -/
theorem full_frequency_rank : Module.finrank ℝ (realFrequencySpan frequencies) = 3 := by
  have hle : Module.finrank ℝ (realFrequencySpan frequencies) ≤ 3 := by
    simpa [Phase, Module.finrank_fintype_fun_eq_card] using (realFrequencySpan frequencies).finrank_le
  by_contra hn
  obtain ⟨d, hd, ho⟩ := exists_integer_normal_of_finrank_le_two frequencies (by omega)
  have h0 := ho (g 1 0 0) (by decide +kernel)
  have h1 := ho (g 0 1 0) (by decide +kernel)
  have h2 := ho (g 0 1 1) (by decide +kernel)
  simp [Fin.sum_univ_three, g] at h0 h1 h2
  apply hd
  funext i
  fin_cases i <;> simp_all

theorem coefficient_stored (i : Fin 9) : tensor.coefficient (freq i) 0 0 = weight i := by
  have nz : ∀ j, freq j ≠ 0 := by decide +kernel
  have sep : ∀ i j, -freq j ≠ freq i := by decide +kernel
  have inj (l m : Fin 9) : freq l = freq m ↔ l = m := emb.injective.eq_iff
  simp [TrigTensor.coefficient, tensor, frequencies, Finset.sum_map, emb, nz, sep, inj]

/-- Three actual nonzero coefficients already rule out an invariant lattice
direction, independently of any redundant entries in the finite support. -/
theorem no_integer_normal (d : Index)
    (ho : ∀ q, tensor.coefficient q 0 0 ≠ 0 → ∑ i, d i * q i = 0) : d = 0 := by
  have hn (j : Fin 9) (hj : weight j ≠ 0) := ho (freq j) (by rw [coefficient_stored]; exact hj)
  have h0 := hn 3 (by intro h; have hh := congrArg Complex.re h; change (-15 : ℝ)/200 = 0 at hh; norm_num at hh)
  have h1 := hn 0 (by intro h; have hh := congrArg Complex.re h; change (-60 : ℝ)/200 = 0 at hh; norm_num at hh)
  have h2 := hn 1 (by intro h; have hh := congrArg Complex.re h; change (-5 : ℝ)/200 = 0 at hh; norm_num at hh)
  change (∑ i, d i * (g 1 0 0) i) = 0 at h0
  change (∑ i, d i * (g 0 1 0) i) = 0 at h1
  change (∑ i, d i * (g 0 1 1) i) = 0 at h2
  simp [Fin.sum_univ_three, g] at h0 h1 h2
  funext i
  fin_cases i <;> simp_all

/-- A normalized energy unit equals four squared reciprocal half-periods. -/
def energy (e : ℝ) := 4 * Real.pi^2 * e

def omitted (e : ℝ) : Prop := ∃ k, ¬ Present tensor.field k (energy e)

theorem omitted_of_negative {e : ℝ} (he : e < 0) : omitted e := by
  refine ⟨0, fun h => ?_⟩
  have hh := present_nonneg (by norm_num : (0 : ℝ) ≤ 1/50) tensor.boundedField elliptic h
  exact (not_le_of_gt (mul_neg_of_pos_of_neg (by positivity : 0 < 4 * Real.pi^2) he)) hh

theorem omitted_universal_low (e : ℝ) (h0 : 0 ≤ e) (h1 : e < 1/50) : omitted e := by
  apply tensor.noFlatOn_low (1/50) (by norm_num) elliptic
  exact ⟨mul_nonneg (by positivity) h0, mul_lt_mul_of_pos_left h1 (by positivity)⟩

private theorem component_gap (u : FormVector corner) (j : Fin 3) :
    Real.pi^2 * ‖u.val‖^2 ≤ ∫ x, ‖u.grad j x‖^2 := by
  have hg (n : Index) : Real.pi^2 ≤ momentum corner n j^2 := by
    have hi : (1 : ℤ) ≤ (2*n j+1)^2 := by
      have hp := sq_pos_of_ne_zero (show 2*n j+1 ≠ 0 by omega)
      omega
    have hr : (1 : ℝ) ≤ (2*(n j : ℝ)+1)^2 := by exact_mod_cast hi
    have h := mul_le_mul_of_nonneg_left hr (sq_nonneg Real.pi)
    unfold momentum corner
    nlinarith only [h]
  rw [← mass_eq_norm, mass, ← tsum_mul_left, ← (hasSum_sq_mFourierCoeff (u.grad j)).tsum_eq]
  apply ((hasSum_sq_mFourierCoeff u.val).summable.mul_left _).tsum_le_tsum _
    (hasSum_sq_mFourierCoeff (u.grad j)).summable
  intro n
  rw [u.grad_coeff, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  exact mul_le_mul_of_nonneg_right (hg n) (sq_nonneg _)

private def diagonalFloor (i : Fin 3) : ℝ := if i = 0 then 1/50 else 1

private theorem weighted_floor (u : FormVector corner) :
    (∑ j, diagonalFloor j * ∫ x, ‖u.grad j x‖^2) ≤ (weakForm tensor.field u u).re := by
  have hint (j : Fin 3) : Integrable (fun x => ‖u.grad j x‖^2) :=
    (Lp.memLp (u.grad j)).integrable_norm_pow (by decide : 2 ≠ 0)
  have hpair : Integrable (fun x => pairing tensor.field x (fun i => u.grad i x) (fun j => u.grad j x)) := by
    obtain ⟨b, hb⟩ := tensor.boundedField.bound
    apply integrable_finsetSum _; intro i _
    apply integrable_finsetSum _; intro j _
    apply (L2.integrable_inner (𝕜 := ℂ) (u.grad i) (u.grad j)).bdd_mul
    · exact Complex.continuous_ofReal.comp_aestronglyMeasurable (tensor.boundedField.measurable i j)
    · simpa using hb i j
  have hpoint (x : Cell) (v : Fin 3 → ℂ) :
      (∑ j, diagonalFloor j * ‖v j‖^2) ≤ (pairing tensor.field x v v).re := by
    have h1 := (abs_le.mp (char_bounds (g 0 1 0) x).1).2
    have h2 := (abs_le.mp (char_bounds (g 0 1 1) x).1).2
    have ha : 1/50 ≤ alpha x := by linarith [alpha_floor x]
    simp only [pairing, field_eq, apply_ite, Complex.ofReal_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Complex.re_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i = 0
    · simpa [hi, diagonalFloor, Complex.mul_re, ← Complex.ofReal_pow] using
        mul_le_mul_of_nonneg_right ha (sq_nonneg ‖v 0‖)
    · simp [hi, diagonalFloor, ← Complex.ofReal_pow]
  change _ ≤ RCLike.re (∫ x, pairing tensor.field x (fun i => u.grad i x) (fun j => u.grad j x))
  rw [← integral_re hpair]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun j _ => (hint j).const_mul _)]
  exact integral_mono (integrable_finsetSum _ fun j _ => (hint j).const_mul _) hpair.re
    (fun x => hpoint x _)

/-- The two transverse conductivities are exactly one. Their two independent
corner gaps give unconditional physical omission below e = 101/200. -/
theorem omitted_corner (e : ℝ) (he : e < 101/200) : ¬ Present tensor.field corner (energy e) := by
  rintro ⟨u, hu, hw⟩
  have hbound := (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (component_gap u i)
      (show 0 ≤ diagonalFloor i by unfold diagonalFloor; split <;> norm_num)).trans (weighted_floor u)
  rw [hw u, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hbound
  have hm : (inner ℂ u.val u.val).re = ‖u.val‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  rw [hm] at hbound
  simp [Fin.sum_univ_three, diagonalFloor, show (2 : Fin 3) ≠ 0 by decide] at hbound
  have hmass : 0 < Real.pi^2 * ‖u.val‖^2 := by positivity
  unfold energy at hbound
  nlinarith only [hbound, mul_lt_mul_of_pos_right he hmass]

/-- Assembly of the three published ranges for the *same* coefficient. The
middle hypothesis includes both endpoints, and its high overlap is exact. -/
theorem noFlat_of_three_ranges
    (low : ∀ e : ℝ, e ∈ Set.Icc 0 (1238/100 : ℝ) → omitted e)
    (middle : ∀ e : ℝ, e ∈ Set.Icc (1238/100 : ℝ) (1264102/100 : ℝ) → omitted e)
    (high : ∀ e : ℝ, (12593 : ℝ) ≤ e → omitted e) : NoFlatOn tensor.field Set.univ := by
  intro E _
  let e := E / (4 * Real.pi^2)
  have he : E = energy e := by
    unfold energy e
    field_simp
  rw [he]
  change omitted e
  by_cases h0 : e < 0
  · exact omitted_of_negative h0
  by_cases hl : e ≤ 1238/100
  · exact low _ ⟨le_of_not_gt h0, hl⟩
  by_cases hm : e ≤ 1264102/100
  · exact middle _ ⟨le_of_not_ge hl, hm⟩
  · exact high _ (by linarith)

theorem high_overlap : (1264102 : ℚ)/100 - 12593 = 2401/50 := by norm_num

end PeriodicAcoustic.Class49
