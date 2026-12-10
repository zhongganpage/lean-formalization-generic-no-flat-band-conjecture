import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-! Exact constraints on the constant parts of the two Class 214 paths. -/

noncomputable section

namespace PeriodicAcoustic.Class214

open Matrix

section Trace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coordinate projection onto the marked axis. -/
def coordinateProjection (t : ι) : Matrix ι ι ℝ :=
  Matrix.diagonal (Pi.single t 1)

omit [Fintype ι] in
@[simp] private theorem coordinateProjection_apply (t i j : ι) :
    coordinateProjection t i j = if i = t ∧ j = t then 1 else 0 := by
  by_cases hi : i = t
  · subst i
    by_cases hj : j = t
    · subst j
      simp [coordinateProjection]
    · simp [coordinateProjection, hj, Ne.symm hj]
  · simp [coordinateProjection, Matrix.diagonal_apply, hi]

private theorem trace_coordinateProjection (t : ι) :
    (coordinateProjection t).trace = 1 := by
  simp [coordinateProjection]

private theorem mul_coordinateProjection {A : Matrix ι ι ℝ} {t : ι} {a : ℝ}
    (ht : ∀ i, A i t = (Pi.single t a : ι → ℝ) i) :
    A * coordinateProjection t = a • coordinateProjection t := by
  ext i j
  by_cases hj : j = t
  · subst j
    by_cases hi : i = t <;>
      simp [coordinateProjection, Matrix.mul_diagonal, ht, hi]
  · have h : coordinateProjection t i j = 0 := by simp [hj]
    rw [coordinateProjection, Matrix.mul_diagonal]
    change A i j * (Pi.single t 1 : ι → ℝ) j = a * coordinateProjection t i j
    rw [Pi.single_eq_of_ne hj, h, mul_zero, mul_zero]

private theorem coordinateProjection_mul {A : Matrix ι ι ℝ} {t : ι} {a : ℝ}
    (ht : ∀ j, A t j = (Pi.single t a : ι → ℝ) j) :
    coordinateProjection t * A = a • coordinateProjection t := by
  ext i j
  by_cases hi : i = t
  · subst i
    by_cases hj : j = t
    · subst j
      simp [coordinateProjection, Matrix.diagonal_mul, ht]
    · simp [coordinateProjection, Matrix.diagonal_mul, ht, hj, Ne.symm hj]
  · have h : coordinateProjection t i j = 0 := by simp [hi]
    rw [coordinateProjection, Matrix.diagonal_mul]
    change (Pi.single t 1 : ι → ℝ) i * A i j = a * coordinateProjection t i j
    rw [Pi.single_eq_of_ne hi, h, zero_mul, mul_zero]

private theorem coordinateProjection_idempotent (t : ι) :
    coordinateProjection t * coordinateProjection t = coordinateProjection t := by
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases hi : i = t <;> simp [coordinateProjection, hi]
  · simp [coordinateProjection, hij]

private theorem coordinateProjection_mul_inv {A : Matrix ι ι ℝ} {t : ι} {a : ℝ}
    (hA : IsUnit A.det) (ha : a ≠ 0) (ht : ∀ j, A t j = (Pi.single t a : ι → ℝ) j) :
    coordinateProjection t * A⁻¹ = a⁻¹ • coordinateProjection t := by
  have h := congrArg (fun B : Matrix ι ι ℝ => B * A⁻¹) (coordinateProjection_mul ht)
  have hs : (coordinateProjection t * A) * A⁻¹ = coordinateProjection t := by
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hA, Matrix.mul_one]
  rw [hs, Matrix.smul_mul] at h
  have hh := congrArg (fun B : Matrix ι ι ℝ => a⁻¹ • B) h
  simpa only [smul_smul, inv_mul_cancel₀ ha, one_smul] using hh.symm

private theorem mul_rightInverse_add_coordinateProjection
    {A : Matrix ι ι ℝ} {t : ι} {a d : ℝ}
    (hA : IsUnit A.det) (ha : a ≠ 0) (has : a + d ≠ 0)
    (hcol : ∀ i, A i t = (Pi.single t a : ι → ℝ) i)
    (hrow : ∀ j, A t j = (Pi.single t a : ι → ℝ) j) :
    (A + d • coordinateProjection t) *
      (A⁻¹ + ((a + d)⁻¹ - a⁻¹) • coordinateProjection t) = 1 := by
  let E := coordinateProjection t
  let c := (a + d)⁻¹ - a⁻¹
  have hc : a * c + d * a⁻¹ + d * c = 0 := by
    dsimp [c]
    field_simp
    ring
  change (A + d • E) * (A⁻¹ + c • E) = 1
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_nonsing_inv _ hA, E, mul_coordinateProjection hcol, smul_add,
    coordinateProjection_mul_inv hA ha hrow, coordinateProjection_idempotent, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination (coordinateProjection t i j) * hc

private theorem inv_add_coordinateProjection
    {A : Matrix ι ι ℝ} {t : ι} {a d : ℝ}
    (hA : IsUnit A.det) (ha : a ≠ 0) (has : a + d ≠ 0)
    (hcol : ∀ i, A i t = (Pi.single t a : ι → ℝ) i)
    (hrow : ∀ j, A t j = (Pi.single t a : ι → ℝ) j) :
    (A + d • coordinateProjection t)⁻¹ =
      A⁻¹ + ((a + d)⁻¹ - a⁻¹) • coordinateProjection t :=
  Matrix.inv_eq_right_inv (mul_rightInverse_add_coordinateProjection hA ha has hcol hrow)

/-- Positive coefficient removed from the second axis in the inverse-trace path. -/
def inverseTraceSubtraction (a b s : ℝ) : ℝ := b ^ 2 * s / (a ^ 2 + (a + b) * s)

theorem inverseTraceSubtraction_bounds {a b s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : 0 ≤ s) :
    0 ≤ inverseTraceSubtraction a b s ∧
      inverseTraceSubtraction a b s < b ^ 2 / (a + b) := by
  have hab : 0 < a+b := add_pos ha hb
  have hd : 0 < a^2+(a+b)*s := add_pos_of_pos_of_nonneg (sq_pos_of_pos ha)
    (mul_nonneg hab.le hs)
  unfold inverseTraceSubtraction
  refine ⟨div_nonneg (mul_nonneg (sq_nonneg _) hs) hd.le, ?_⟩
  apply (div_lt_div_iff₀ hd hab).mpr
  nlinarith only [mul_pos (sq_pos_of_pos ha) (sq_pos_of_pos hb)]

theorem inverseTraceSubtraction_formula {a b s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : 0 ≤ s) :
    (b - inverseTraceSubtraction a b s)⁻¹ = b⁻¹ + a⁻¹ - (a+s)⁻¹ := by
  have hab : 0 < a+b := add_pos ha hb
  have has : 0 < a+s := add_pos_of_pos_of_nonneg ha hs
  have hd : 0 < a^2+(a+b)*s := add_pos_of_pos_of_nonneg (sq_pos_of_pos ha)
    (mul_nonneg hab.le hs)
  have hweight : b - inverseTraceSubtraction a b s = b * a * (a+s) / (a^2+(a+b)*s) := by
    unfold inverseTraceSubtraction
    field_simp
    ring
  rw [hweight, inv_div]
  field_simp
  ring

theorem inverseTraceSubtraction_hasDerivAt {a b s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : 0 ≤ s) :
    HasDerivAt (inverseTraceSubtraction a b)
      (b ^ 2 * a ^ 2 / (a ^ 2 + (a + b) * s)^2) s := by
  have hd : 0 < a^2+(a+b)*s := add_pos_of_pos_of_nonneg (sq_pos_of_pos ha)
    (mul_nonneg (add_pos ha hb).le hs)
  have hden : HasDerivAt (fun x : ℝ => a^2+(a+b)*x) (a+b) s := by
    simpa using ((hasDerivAt_id s).const_mul (a+b)).const_add (a^2)
  have hnum : HasDerivAt (fun x : ℝ => b^2*x) (b^2) s := by
    simpa using (hasDerivAt_id s).const_mul (b^2)
  have h := hnum.div hden hd.ne'
  change HasDerivAt (inverseTraceSubtraction a b) _ s at h
  convert h using 1
  ring

/-- Positive-sign derivative that enters the shifted form (H_r) in the
normalized inverse-trace path. -/
theorem inverseTraceReciprocalSubtraction_hasDerivAt {a b r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    HasDerivAt (fun x => -inverseTraceSubtraction a b x⁻¹)
      (b ^ 2 * a ^ 2 / (a+b+a^2*r)^2) r := by
  have hd : 0 < a+b+a^2*r :=
    add_pos (add_pos ha hb) (mul_pos (sq_pos_of_pos ha) hr)
  have hd' : HasDerivAt (fun x : ℝ => a+b+a^2*x) (a^2) r := by
    simpa using ((hasDerivAt_id r).const_mul (a^2)).const_add (a+b)
  have h := ((hasDerivAt_const r (-(b^2))).div hd' hd.ne')
  rw [show ((0 : ℝ) * (a+b+a^2*r) - -(b^2)*a^2) / (a+b+a^2*r)^2 =
      b^2*a^2/(a+b+a^2*r)^2 by ring] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hr] with x hx
  have hx' : 0 < a+b+a^2*x :=
    add_pos (add_pos ha hb) (mul_pos (sq_pos_of_pos ha) hx)
  have hx'' : 0 < a^2+(a+b)*x⁻¹ :=
    add_pos (sq_pos_of_pos ha) (mul_pos (add_pos ha hb) (inv_pos.mpr hx))
  change -inverseTraceSubtraction a b x⁻¹ = (-b^2) / (a+b+a^2*x)
  unfold inverseTraceSubtraction
  field_simp
  ring

/-- The inverse trace of a mean matrix is unchanged by the two coordinated
constant diagonal updates. The hypotheses say that the marked axes are
eigenvectors, expressed in the original symmetric matrix coordinates. -/
theorem inverseTrace_path_preserves_trace
    (A : Matrix ι ι ℝ) (hA : IsUnit A.det) (hSym : Aᵀ = A)
    {t y : ι} (hty : t ≠ y) {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 ≤ s)
    (ht : ∀ i, A i t = (Pi.single t a : ι → ℝ) i) (hy : ∀ i, A i y = (Pi.single y b : ι → ℝ) i) :
    ((A + s • coordinateProjection t -
        inverseTraceSubtraction a b s • coordinateProjection y)⁻¹).trace = A⁻¹.trace := by
  let A₁ := A + s • coordinateProjection t
  let d := inverseTraceSubtraction a b s
  have has : 0 < a+s := add_pos_of_pos_of_nonneg ha hs
  have hbd₂ : d < b^2/(a+b) := (inverseTraceSubtraction_bounds ha hb hs).2
  have hbd₃ : b^2/(a+b) < b := by
    apply (div_lt_iff₀ (add_pos ha hb)).mpr
    nlinarith only [mul_pos ha hb]
  have hbd : b-d ≠ 0 := by linarith
  have hrow {i j : ι} : A i j = A j i := by
    simpa using (congrArg (fun M : Matrix ι ι ℝ => M j i) hSym)
  have hupdate₁ := inv_add_coordinateProjection hA ha.ne' has.ne' ht
    (fun j => (hrow (i := t) (j := j)).trans (ht j))
  have hA₁ : IsUnit A₁.det := by
    apply Matrix.isUnit_det_of_right_inverse
    exact mul_rightInverse_add_coordinateProjection hA ha.ne' has.ne' ht
      (fun j => (hrow (i := t) (j := j)).trans (ht j))
  have hycol (i : ι) : A₁ i y = (Pi.single y b : ι → ℝ) i := by
    simp [A₁, hy, Ne.symm hty]
  have hyrow (j : ι) : A₁ y j = (Pi.single y b : ι → ℝ) j := by
    simp [A₁, hrow (i := y) (j := j), hy, Ne.symm hty]
  rw [sub_eq_add_neg, ← neg_smul]
  change ((A₁ + (-d) • coordinateProjection y)⁻¹).trace = A⁻¹.trace
  rw [inv_add_coordinateProjection hA₁ hb.ne' (by simpa only [sub_eq_add_neg] using hbd)
    hycol hyrow, show A₁⁻¹ = _ from hupdate₁]
  simp only [Matrix.trace_add, Matrix.trace_smul, trace_coordinateProjection, smul_eq_mul,
    mul_one, ← sub_eq_add_neg]
  rw [inverseTraceSubtraction_formula ha hb hs]
  ring

end Trace

section Determinant

open Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Reciprocal power that compensates for increasing a marked active direction. -/
def passiveScale (q : ℕ) (γ s : ℝ) : ℝ := (1 + γ * s) ^ (-(q : ℝ)⁻¹)

theorem passiveScale_pow_card {q : ℕ} (hq : 0 < q) {γ s : ℝ} (h : 0 < 1+γ*s) :
    (passiveScale q γ s)^q = (1+γ*s)⁻¹ := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [passiveScale, ← Real.rpow_mul_natCast h.le,
    show -(q:ℝ)⁻¹ * (q:ℝ) = -1 by rw [neg_mul, inv_mul_cancel₀ hq'], Real.rpow_neg_one]

/-- The exact determinant identity, with arbitrary finite active and passive
matrix blocks and a rank-one active update. -/
theorem determinant_path_preserves_determinant
    (A : Matrix ι ι ℝ) (P : Matrix κ κ ℝ) (v : ι → ℝ) (hA : IsUnit A.det)
    [Nonempty κ] (s : ℝ) (hs : 0 < 1+(v ⬝ᵥ (A⁻¹ *ᵥ v))*s) :
    let γ := v ⬝ᵥ (A⁻¹ *ᵥ v)
    let U := Matrix.replicateCol Unit (s • v)
    let V := Matrix.replicateRow Unit v
    (Matrix.fromBlocks (A+U*V) 0 0 (passiveScale (Fintype.card κ) γ s • P)).det =
      (Matrix.fromBlocks A 0 0 P).det := by
  dsimp only
  rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul,
    Matrix.det_add_replicateCol_mul_replicateRow hA, passiveScale_pow_card Fintype.card_pos hs]
  have he :
      (1 + Matrix.replicateRow Unit v * A⁻¹ * Matrix.replicateCol Unit (s • v)).det =
        1 + (v ⬝ᵥ (A⁻¹ *ᵥ v))*s := by
    rw [Matrix.det_unique]
    change ((1 : Matrix Unit Unit ℝ) + Matrix.replicateRow Unit v * A⁻¹ *
        Matrix.replicateCol Unit (s • v)) () () = _
    simp only [Matrix.add_apply, Matrix.one_apply_eq]
    congr 1
    rw [Matrix.mul_assoc]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
      mul_comm, mul_left_comm]
  rw [he]
  field_simp

/-- The normalized passive scale (r^{1+1/q}(r+gamma)^{-1/q}),
factored as (r) times a positive increasing factor. -/
def normalizedPassiveScale (q : ℕ) (γ r : ℝ) :=
  r * (r/(r+γ)) ^ (q : ℝ)⁻¹

theorem normalizedPassiveScale_formula (q : ℕ) {γ r : ℝ} (hγ : 0 < γ) (hr : 0 < r) :
    normalizedPassiveScale q γ r = r^(1+(q : ℝ)⁻¹) * (r + γ)^(-(q : ℝ)⁻¹) := by
  rw [normalizedPassiveScale, Real.div_rpow hr.le (add_pos hr hγ).le,
    Real.rpow_add hr, Real.rpow_one, Real.rpow_neg (add_pos hr hγ).le, div_eq_mul_inv, mul_assoc]

theorem normalizedPassiveScale_hasDerivAt {q : ℕ} {γ r : ℝ} (hγ : 0 < γ) (hr : 0 < r) :
    HasDerivAt (normalizedPassiveScale q γ)
      ((r/(r+γ))^(q : ℝ)⁻¹ +
        r*((q : ℝ)⁻¹ * (r/(r+γ))^((q : ℝ)⁻¹-1) * (γ/(r+γ)^2))) r := by
  have hd : 0 < r+γ := add_pos hr hγ
  have hratio : HasDerivAt (fun x : ℝ => x/(x+γ)) (γ/(r+γ)^2) r := by
    have h := (hasDerivAt_id r).div ((hasDerivAt_id r).add_const γ) hd.ne'
    change HasDerivAt (fun x : ℝ => x/(x+γ)) _ r at h
    convert h using 1
    simp
  have hp := (Real.hasDerivAt_rpow_const
    (x := r/(r+γ)) (p := (q : ℝ)⁻¹) (Or.inl (div_pos hr hd).ne')).comp r hratio
  have h := (hasDerivAt_id r).mul hp
  change HasDerivAt (normalizedPassiveScale q γ) _ r at h
  convert h using 1
  simp

theorem normalizedPassiveScale_le_mul_deriv {q : ℕ} {γ r : ℝ} (hγ : 0 < γ) (hr : 0 < r) :
    normalizedPassiveScale q γ r ≤ r * deriv (normalizedPassiveScale q γ) r := by
  rw [(normalizedPassiveScale_hasDerivAt (q := q) hγ hr).deriv, normalizedPassiveScale]
  have hd : 0 < r+γ := add_pos hr hγ
  have hextra : 0 ≤ r * ((q : ℝ)⁻¹ * (r/(r+γ))^((q : ℝ)⁻¹-1) * (γ/(r+γ)^2)) :=
    mul_nonneg hr.le (mul_nonneg (mul_nonneg (inv_nonneg.mpr (by positivity))
      (Real.rpow_nonneg (div_nonneg hr.le hd.le) _))
      (div_nonneg hγ.le (sq_nonneg _)))
  gcongr
  linarith

end Determinant

end PeriodicAcoustic.Class214
