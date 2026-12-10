import PeriodicAcoustic.HermitianInertia

/-! Exact rational verification of the finite weighted Gram inequalities.
Both upper and lower bounds can be tested without square roots. -/

noncomputable section

open Matrix
open scoped Matrix BigOperators

namespace PeriodicAcoustic.Inertia

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq κ] in
private theorem gram_apply (M : Matrix ι κ ℝ) (w : ι → ℝ) (x : κ → ℝ) :
    x ⬝ᵥ ((Mᵀ * diagonal w * M) *ᵥ x) = ∑ i, w i * ((M *ᵥ x) i)^2 := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct]
  exact Finset.sum_congr rfl fun i _ => by rw [mulVec_diagonal]; ring

private theorem cast_diagonal (w : κ → ℚ) :
    realMatrix (diagonal w) = diagonal (fun i => (w i : ℝ)) := by
  ext i j
  by_cases h : i = j <;> simp [realMatrix, RingHom.mapMatrix_apply, h]

/-- Nonnegative rational pivots in a checked congruence imply that the
real quadratic form is nonnegative, including at zero pivots. -/
theorem RationalFactor.quadratic_nonneg_of_pivots (c : RationalFactor κ) (A : Matrix κ κ ℚ)
    (h : c.passes A = true) (hp : ∀ i, 0 ≤ c.pivots i) (x : κ → ℝ) :
    0 ≤ x ⬝ᵥ (realMatrix A *ᵥ x) := by
  obtain ⟨_,hA⟩ := of_decide_eq_true h
  have ht : realMatrix c.transformᵀ = (realMatrix c.transform)ᵀ := rfl
  rw [hA, show realMatrix (c.transformᵀ * diagonal c.pivots * c.transform) =
      realMatrix c.transformᵀ * realMatrix (diagonal c.pivots) * realMatrix c.transform by
        exact ((Rat.castHom ℝ).mapMatrix (m := κ)).map_mul _ _ |>.trans
          (congrArg (fun M => M * realMatrix c.transform) (((Rat.castHom ℝ).mapMatrix (m := κ)).map_mul _ _)),
    ht, cast_diagonal, gram_apply]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (by exact_mod_cast hp i) (sq_nonneg _)

private def castRectangular (M : Matrix ι κ ℚ) : Matrix ι κ ℝ := M.map (Rat.castHom ℝ)

private def realEnergy (w : κ → ℚ) (x : κ → ℝ) : ℝ := ∑ i, (w i : ℝ) * (x i)^2

private theorem cast_gram (M : Matrix ι κ ℚ) (w : ι → ℚ) :
    realMatrix (Mᵀ * diagonal w * M) =
      (castRectangular M)ᵀ * diagonal (fun i => (w i : ℝ)) * castRectangular M := by
  change (Mᵀ * diagonal w * M).map (Rat.castHom ℝ) = _
  rw [Matrix.map_mul, Matrix.map_mul]
  rw [show (diagonal w : Matrix ι ι ℚ).map (Rat.castHom ℝ) = diagonal (fun i => (w i : ℝ)) from
    cast_diagonal w]
  rfl

private theorem dot_mulVec_diagonal_energy (w : κ → ℚ) (x : κ → ℝ) :
    x ⬝ᵥ (realMatrix (diagonal w) *ᵥ x) = realEnergy w x := by
  rw [cast_diagonal, dotProduct]
  exact Finset.sum_congr rfl fun i _ => by rw [mulVec_diagonal]; ring

private theorem dot_mulVec_gram_energy (M : Matrix ι κ ℚ) (w : ι → ℚ) (x : κ → ℝ) :
    x ⬝ᵥ (realMatrix (Mᵀ * diagonal w * M) *ᵥ x) = realEnergy w (castRectangular M *ᵥ x) := by
  rw [cast_gram, gram_apply]
  rfl

omit [DecidableEq κ] in
private theorem realEnergy_scale (β : ℚ) (w : κ → ℚ) (x : κ → ℝ) :
    realEnergy (fun i => β * w i) x = (β : ℝ) * realEnergy w x := by
  simp only [realEnergy, Rat.cast_mul, mul_assoc, Finset.mul_sum]

private theorem real_gram_comparison_apply (M : Matrix ι κ ℚ) (w : κ → ℚ) (v : ι → ℚ)
    (β : ℚ) (x : κ → ℝ) :
    x ⬝ᵥ (realMatrix (diagonal (fun i => β * w i) - Mᵀ * diagonal v * M) *ᵥ x) =
      (β : ℝ) * realEnergy w x - realEnergy v (castRectangular M *ᵥ x) := by
  rw [show realMatrix (diagonal (fun i => β * w i) - Mᵀ * diagonal v * M) =
      realMatrix (diagonal (fun i => β * w i)) - realMatrix (Mᵀ * diagonal v * M) from
        ((Rat.castHom ℝ).mapMatrix (m := κ)).map_sub _ _,
    sub_mulVec, dotProduct_sub, dot_mulVec_diagonal_energy, dot_mulVec_gram_energy, realEnergy_scale]

private theorem real_gram_comparison_apply_rev (M : Matrix ι κ ℚ) (w : κ → ℚ) (v : ι → ℚ)
    (β : ℚ) (x : κ → ℝ) :
    x ⬝ᵥ (realMatrix (Mᵀ * diagonal v * M - diagonal (fun i => β * w i)) *ᵥ x) =
      realEnergy v (castRectangular M *ᵥ x) - (β : ℝ) * realEnergy w x := by
  rw [show realMatrix (Mᵀ * diagonal v * M - diagonal (fun i => β * w i)) =
      realMatrix (Mᵀ * diagonal v * M) - realMatrix (diagonal (fun i => β * w i)) from
        ((Rat.castHom ℝ).mapMatrix (m := κ)).map_sub _ _,
    sub_mulVec, dotProduct_sub, dot_mulVec_diagonal_energy, dot_mulVec_gram_energy, realEnergy_scale]

/-- The rational block matrix for multiplication by a rectangular matrix
with rational real and imaginary parts. -/
def rationalComplexBlock (M N : Matrix ι κ ℚ) : Matrix (ι ⊕ ι) (κ ⊕ κ) ℚ :=
  fromBlocks M (-N) N M

/-- Complex entries represented by pairs of rationals. -/
def rationalComplexMatrix (M N : Matrix ι κ ℚ) : Matrix ι κ ℂ :=
  fun i j => ⟨(M i j : ℝ), (N i j : ℝ)⟩

private def realCoordinates (x : κ → ℂ) : κ ⊕ κ → ℝ := Sum.elim (fun i => (x i).re) (fun i => (x i).im)

/-- The squared weighted Euclidean norm on finite complex coordinates. -/
def complexWeightedEnergy (w : κ → ℚ) (x : κ → ℂ) : ℝ :=
  ∑ i, (w i : ℝ) * ‖x i‖^2

omit [DecidableEq κ] in
private theorem realEnergy_realCoordinates (w : κ → ℚ) (x : κ → ℂ) :
    realEnergy (Sum.elim w w) (realCoordinates x) = complexWeightedEnergy w x := by
  simp only [realEnergy, realCoordinates, complexWeightedEnergy, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib, Complex.sq_norm, Complex.normSq_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
private theorem rationalComplexBlock_apply (M N : Matrix ι κ ℚ) (x : κ → ℂ) :
    castRectangular (rationalComplexBlock M N) *ᵥ realCoordinates x =
      realCoordinates (rationalComplexMatrix M N *ᵥ x) := by
  have hcast : castRectangular (rationalComplexBlock M N) =
      fromBlocks (castRectangular M) (-castRectangular N) (castRectangular N) (castRectangular M) := by
    ext (i | i) (j | j) <;> simp [castRectangular, rationalComplexBlock]
  rw [hcast, fromBlocks_mulVec]
  ext (i | i) <;> simp [realCoordinates, rationalComplexMatrix, castRectangular,
    mulVec, dotProduct, Complex.mul_re, Complex.mul_im, Finset.sum_add_distrib,
    sub_eq_add_neg, neg_mul, Finset.sum_neg_distrib, add_comm]

/-- A rational Gram comparison giving an upper bound on a weighted
complex squared norm. -/
def upperWeightedGram (M N : Matrix ι κ ℚ) (w : κ → ℚ) (v : ι → ℚ) (β : ℚ) :
    Matrix (κ ⊕ κ) (κ ⊕ κ) ℚ :=
  let T := rationalComplexBlock M N
  diagonal (fun i => β * Sum.elim w w i) - Tᵀ * diagonal (Sum.elim v v) * T

/-- A rational Gram comparison giving a lower bound on a weighted
complex squared norm. -/
def lowerWeightedGram (M N : Matrix ι κ ℚ) (w : κ → ℚ) (v : ι → ℚ) (β : ℚ) :
    Matrix (κ ⊕ κ) (κ ⊕ κ) ℚ :=
  let T := rationalComplexBlock M N
  Tᵀ * diagonal (Sum.elim v v) * T - diagonal (fun i => β * Sum.elim w w i)

omit [Fintype κ] in
theorem upperWeightedGram_isSymm (M N : Matrix ι κ ℚ) (w : κ → ℚ) (v : ι → ℚ) (β : ℚ) :
    (upperWeightedGram M N w v β).IsSymm := by
  unfold Matrix.IsSymm upperWeightedGram
  simp only [transpose_sub,transpose_mul,transpose_transpose,diagonal_transpose,Matrix.mul_assoc]

omit [Fintype κ] in
theorem lowerWeightedGram_isSymm (M N : Matrix ι κ ℚ) (w : κ → ℚ) (v : ι → ℚ) (β : ℚ) :
    (lowerWeightedGram M N w v β).IsSymm := by
  unfold Matrix.IsSymm lowerWeightedGram
  simp only [transpose_sub,transpose_mul,transpose_transpose,diagonal_transpose,Matrix.mul_assoc]

private theorem cast_rational_quadratic {I : Type*} [Fintype I] [DecidableEq I] (D : Matrix I I ℚ) (y : I → ℚ) :
    ((y ⬝ᵥ (D *ᵥ y) : ℚ) : ℝ) =
      (fun i => (y i : ℝ)) ⬝ᵥ (realMatrix D *ᵥ fun i => (y i : ℝ)) := by
  simp [realMatrix,dotProduct,mulVec,Rat.cast_sum,Rat.cast_mul]

/-- Every valid upper weighted complex energy inequality makes the rational
verification matrix nonnegative on all rational vectors. -/
theorem upperWeightedGram_nonnegative (M N : Matrix ι κ ℚ) (w : κ → ℚ) (v : ι → ℚ) (β : ℚ)
    (h : ∀ x, complexWeightedEnergy v (rationalComplexMatrix M N *ᵥ x) ≤ (β : ℝ) * complexWeightedEnergy w x)
    (y : κ ⊕ κ → ℚ) : 0 ≤ y ⬝ᵥ (upperWeightedGram M N w v β *ᵥ y) := by
  let x (i : κ) : ℂ := ⟨(y (Sum.inl i) : ℝ),(y (Sum.inr i) : ℝ)⟩
  have hx : realCoordinates x = fun i => (y i : ℝ) := by funext i; cases i <;> rfl
  apply (Rat.cast_nonneg (K := ℝ)).mp
  rw [cast_rational_quadratic,← hx]
  unfold upperWeightedGram
  rw [real_gram_comparison_apply,
    rationalComplexBlock_apply,realEnergy_realCoordinates,realEnergy_realCoordinates,sub_nonneg]
  exact h x

/-- Every valid lower weighted complex energy inequality makes the rational
verification matrix nonnegative on all rational vectors. -/
theorem lowerWeightedGram_nonnegative (M N : Matrix ι κ ℚ) (w : κ → ℚ) (v : ι → ℚ) (β : ℚ)
    (h : ∀ x, (β : ℝ) * complexWeightedEnergy w x ≤ complexWeightedEnergy v (rationalComplexMatrix M N *ᵥ x))
    (y : κ ⊕ κ → ℚ) : 0 ≤ y ⬝ᵥ (lowerWeightedGram M N w v β *ᵥ y) := by
  let x (i : κ) : ℂ := ⟨(y (Sum.inl i) : ℝ),(y (Sum.inr i) : ℝ)⟩
  have hx : realCoordinates x = fun i => (y i : ℝ) := by funext i; cases i <;> rfl
  apply (Rat.cast_nonneg (K := ℝ)).mp
  rw [cast_rational_quadratic,← hx]
  unfold lowerWeightedGram
  rw [real_gram_comparison_apply_rev,
    rationalComplexBlock_apply,realEnergy_realCoordinates,realEnergy_realCoordinates,sub_nonneg]
  exact h x

/-- Exact verification of an upper weighted complex Gram bound. -/
theorem RationalFactor.upperWeightedGram_sound (c : RationalFactor (κ ⊕ κ))
    (M N : Matrix ι κ ℚ) (w : κ → ℚ) (v : ι → ℚ) (β : ℚ)
    (h : c.passes (upperWeightedGram M N w v β) = true) (hp : ∀ i, 0 ≤ c.pivots i) (x : κ → ℂ) :
    complexWeightedEnergy v (rationalComplexMatrix M N *ᵥ x) ≤ (β : ℝ) * complexWeightedEnergy w x := by
  have hh := c.quadratic_nonneg_of_pivots _ h hp (realCoordinates x)
  unfold upperWeightedGram at hh
  rwa [real_gram_comparison_apply, rationalComplexBlock_apply, realEnergy_realCoordinates,
    realEnergy_realCoordinates, sub_nonneg] at hh

/-- Exact verification of a lower weighted complex Gram bound. -/
theorem RationalFactor.lowerWeightedGram_sound (c : RationalFactor (κ ⊕ κ))
    (M N : Matrix ι κ ℚ) (w : κ → ℚ) (v : ι → ℚ) (β : ℚ)
    (h : c.passes (lowerWeightedGram M N w v β) = true) (hp : ∀ i, 0 ≤ c.pivots i) (x : κ → ℂ) :
    (β : ℝ) * complexWeightedEnergy w x ≤ complexWeightedEnergy v (rationalComplexMatrix M N *ᵥ x) := by
  have hh := c.quadratic_nonneg_of_pivots _ h hp (realCoordinates x)
  unfold lowerWeightedGram at hh
  rwa [real_gram_comparison_apply_rev, rationalComplexBlock_apply, realEnergy_realCoordinates,
    realEnergy_realCoordinates, sub_nonneg] at hh

/-- The weighted Euclidean norm given by the nonnegative weights. -/
def complexWeightedNorm (w : κ → ℚ) (x : κ → ℂ) : ℝ := Real.sqrt (complexWeightedEnergy w x)

omit [DecidableEq κ] in
theorem complexWeightedNorm_sq (w : κ → ℚ) (hw : ∀ i, 0 ≤ w i) (x : κ → ℂ) :
    complexWeightedNorm w x ^ 2 = complexWeightedEnergy w x :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_nonneg (by exact_mod_cast hw i) (sq_nonneg _))

/-- A verified rational upper Gram comparison bounds the weighted norm
by the specified nonnegative rational factor. -/
theorem RationalFactor.upperWeightedNorm_sound (c : RationalFactor (κ ⊕ κ))
    (M N : Matrix ι κ ℚ) (w : κ → ℚ) (v : ι → ℚ) (r : ℚ) (hr : 0 ≤ r)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (h : c.passes (upperWeightedGram M N w v (r^2)) = true) (hp : ∀ i, 0 ≤ c.pivots i) (x : κ → ℂ) :
    complexWeightedNorm v (rationalComplexMatrix M N *ᵥ x) ≤ (r : ℝ) * complexWeightedNorm w x := by
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (by exact_mod_cast hr) (Real.sqrt_nonneg _))).mp
  change complexWeightedNorm v (rationalComplexMatrix M N *ᵥ x) ^ 2 ≤ ((r : ℝ) * complexWeightedNorm w x) ^ 2
  rw [mul_pow, complexWeightedNorm_sq v hv, complexWeightedNorm_sq w hw, ← Rat.cast_pow]
  exact c.upperWeightedGram_sound M N w v (r^2) h hp x

/-- A verified rational lower Gram comparison gives the corresponding
weighted norm lower bound. -/
theorem RationalFactor.lowerWeightedNorm_sound (c : RationalFactor (κ ⊕ κ))
    (M N : Matrix ι κ ℚ) (w : κ → ℚ) (v : ι → ℚ) (r : ℚ) (hr : 0 ≤ r)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (h : c.passes (lowerWeightedGram M N w v (r^2)) = true) (hp : ∀ i, 0 ≤ c.pivots i) (x : κ → ℂ) :
    (r : ℝ) * complexWeightedNorm w x ≤ complexWeightedNorm v (rationalComplexMatrix M N *ᵥ x) := by
  apply (sq_le_sq₀ (mul_nonneg (by exact_mod_cast hr) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mp
  change ((r : ℝ) * complexWeightedNorm w x) ^ 2 ≤ complexWeightedNorm v (rationalComplexMatrix M N *ᵥ x) ^ 2
  rw [mul_pow, complexWeightedNorm_sq v hv, complexWeightedNorm_sq w hw, ← Rat.cast_pow]
  exact c.lowerWeightedGram_sound M N w v (r^2) h hp x

end PeriodicAcoustic.Inertia
