import PeriodicAcoustic.R030PeriodicConnection
import PeriodicAcoustic.R030MagneticFactorization

/-! Evaluate the algebraic clearing identity in the actual smooth
coefficient algebra. -/

noncomputable section

open scoped Matrix

namespace PeriodicAcoustic.Remark030

open private coordinateSlice_at from PeriodicAcoustic.R030PhysicalConnection

private def smoothScalars : Subalgebra ℂ (Position → ℂ) where
  carrier := { f | ContDiff ℝ ⊤ f }
  zero_mem' := by change ContDiff ℝ ⊤ (fun _ : Position => (0 : ℂ)); exact contDiff_const
  one_mem' := by change ContDiff ℝ ⊤ (fun _ : Position => (1 : ℂ)); exact contDiff_const
  add_mem' := by
    intro f g hf hg
    exact (show ContDiff ℝ ⊤ f from hf).add (show ContDiff ℝ ⊤ g from hg)
  mul_mem' := by
    intro f g hf hg
    exact (show ContDiff ℝ ⊤ f from hf).mul (show ContDiff ℝ ⊤ g from hg)
  algebraMap_mem' a := by change ContDiff ℝ ⊤ (fun _ : Position => a); exact contDiff_const

private abbrev SmoothScalar := ↥smoothScalars
private abbrev SmoothMatrix := Matrix (Fin 2) (Fin 2) SmoothScalar

private def smoothPartial (j : Fin 2) (f : SmoothScalar) : SmoothScalar :=
  ⟨coordinateDerivative j f.val, coordinateDerivative_smooth j f.property⟩

private theorem smoothScalar_hasDerivAt (j : Fin 2) (f : SmoothScalar) (p : Position) :
    HasDerivAt (fun t => f.val (coordinateSlice j p t)) ((smoothPartial j f).val p)
      (coordinateValue j p) := by
  have hs : Differentiable ℝ (coordinateSlice j p) := by
    fin_cases j
    · change Differentiable ℝ (fun t : ℝ => (t, p.2))
      fun_prop
    · change Differentiable ℝ (fun t : ℝ => (p.1, t))
      fun_prop
  have hf : Differentiable ℝ f.val := (show ContDiff ℝ ⊤ f.val from f.property).differentiable (by simp)
  exact ((hf.comp hs) _).hasDerivAt

private theorem smoothPartial_add (j : Fin 2) (a b : SmoothScalar) :
    smoothPartial j (a+b) = smoothPartial j a + smoothPartial j b := by
  apply Subtype.ext
  funext p
  have h := (smoothScalar_hasDerivAt j a p).add (smoothScalar_hasDerivAt j b p)
  exact h.deriv

private theorem smoothPartial_mul (j : Fin 2) (a b : SmoothScalar) :
    smoothPartial j (a*b) = smoothPartial j a*b + a*smoothPartial j b := by
  apply Subtype.ext
  funext p
  have h := (smoothScalar_hasDerivAt j a p).mul (smoothScalar_hasDerivAt j b p)
  have hd := h.deriv
  simp only [coordinateSlice_at] at hd
  exact hd

private theorem smoothPartial_zero (j : Fin 2) : smoothPartial j 0 = 0 := by
  apply Subtype.ext
  funext p
  exact deriv_const _ _

private theorem smoothPartial_sum {α : Type*} (j : Fin 2) (s : Finset α) (f : α → SmoothScalar) :
    smoothPartial j (∑ a ∈ s, f a) = ∑ a ∈ s, smoothPartial j (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [smoothPartial_zero]
  | insert b s hb hs => simp [Finset.sum_insert hb, smoothPartial_add, hs]

private def smoothMatrixPartial (j : Fin 2) (M : SmoothMatrix) : SmoothMatrix :=
  fun i l => smoothPartial j (M i l)

private theorem smoothMatrixPartial_add (j : Fin 2) (A B : SmoothMatrix) :
    smoothMatrixPartial j (A+B) = smoothMatrixPartial j A + smoothMatrixPartial j B := by
  exact Matrix.ext fun i l => smoothPartial_add j (A i l) (B i l)

private theorem smoothMatrixPartial_mul (j : Fin 2) (A B : SmoothMatrix) :
    smoothMatrixPartial j (A*B) = smoothMatrixPartial j A*B + A*smoothMatrixPartial j B := by
  ext i l
  simp only [smoothMatrixPartial, Matrix.add_apply, Matrix.mul_apply, smoothPartial_sum,
    smoothPartial_mul, Finset.sum_add_distrib]

private def smoothChiralD (sign : ℂ) (M : SmoothMatrix) : SmoothMatrix :=
  (-Complex.I) • (smoothMatrixPartial 0 M + (sign*Complex.I) • smoothMatrixPartial 1 M)

private theorem smoothChiralD_add (s : ℂ) (A B : SmoothMatrix) :
    smoothChiralD s (A+B) = smoothChiralD s A + smoothChiralD s B := by
  simp only [smoothChiralD, smoothMatrixPartial_add, smul_add]
  abel

private theorem smoothChiralD_mul (s : ℂ) (A B : SmoothMatrix) :
    smoothChiralD s (A*B) = smoothChiralD s A*B + A*smoothChiralD s B := by
  simp only [smoothChiralD, smoothMatrixPartial_mul, smul_add, add_mul, mul_add,
    smul_mul_assoc, mul_smul_comm]
  abel

private theorem trigonometricScalar_smooth (a : Trigonometric) : ContDiff ℝ ⊤ a.val := by
  obtain ⟨c,hc⟩ := trigonometricAlgebra_expansion a.val a.property
  rw [show a.val = fun p => ∑ n ∈ c.support, c n * character n p from funext hc]
  apply ContDiff.sum
  intro i _
  have h : ContDiff ℝ ⊤ (character i) := by
    unfold character
    have h₁ : ContDiff ℝ ⊤ (fun p : Position => (p.1 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    have h₂ : ContDiff ℝ ⊤ (fun p : Position => (p.2 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_snd
    exact (contDiff_const.mul ((contDiff_const.mul h₁).add (contDiff_const.mul h₂))).cexp
  exact contDiff_const.mul h

private def trigSmoothScalar : Trigonometric →ₐ[ℂ] SmoothScalar where
  toFun a := ⟨a.val,trigonometricScalar_smooth a⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

private def trigSmoothMatrix : TrigonometricMatrix →ₐ[ℂ] SmoothMatrix :=
  trigSmoothScalar.mapMatrix

private def smoothQ : SmoothScalar := trigSmoothScalar trigonometricTextureNormSq

private theorem smoothQ_apply (p : Position) : smoothQ.val p = (textureNormSq p.1 p.2 : ℂ) :=
  trigonometricTextureNormSq_apply p

private theorem smoothQ_ne_zero (p : Position) : smoothQ.val p ≠ 0 := by
  rw [smoothQ_apply]
  exact_mod_cast (zero_lt_one.trans_le (textureNormSq_one_le p.1 p.2)).ne'

private def smoothQinv : SmoothScalar :=
  ⟨fun p => (smoothQ.val p)⁻¹, (show ContDiff ℝ ⊤ smoothQ.val from smoothQ.property).inv smoothQ_ne_zero⟩

private def scalarSmoothQ : SmoothMatrixˣ where
  val := Matrix.scalar _ smoothQ
  inv := Matrix.scalar _ smoothQinv
  val_inv := by
    rw [← map_mul, ← map_one (Matrix.scalar _)]
    congr 1
    apply Subtype.ext
    funext p
    exact mul_inv_cancel₀ (smoothQ_ne_zero p)
  inv_val := by
    rw [← map_mul, ← map_one (Matrix.scalar _)]
    congr 1
    apply Subtype.ext
    funext p
    exact inv_mul_cancel₀ (smoothQ_ne_zero p)

private theorem scalarSmoothQ_central (A : SmoothMatrix) : Commute (scalarSmoothQ : SmoothMatrix) A :=
  Matrix.scalar_commute _ (fun _ => Commute.all _ _) _

private theorem scalarSmoothQ_eq :
    (scalarSmoothQ : SmoothMatrix) = trigSmoothMatrix scalarMagneticWeight := by
  ext i l
  by_cases h : i = l <;> simp [scalarSmoothQ, Matrix.scalar, scalarMagneticWeight, h, trigSmoothMatrix,
    smoothQ]

private theorem smoothChiralD_of_trig (A : TrigonometricMatrix) :
    smoothChiralD (-1) (trigSmoothMatrix A) =
      trigSmoothMatrix (minusCoefficientDerivative A) := by
  apply Matrix.ext
  intro i l
  apply Subtype.ext
  funext p
  change (-Complex.I) * (coordinateDerivative 0 (A i l).val p +
      ((-1 : ℂ)*Complex.I)*coordinateDerivative 1 (A i l).val p) =
    (-Complex.I) * (coordinateDerivative 0 (A i l).val p -
      Complex.I*coordinateDerivative 1 (A i l).val p)
  ring

private def smoothMagneticFactor (sign : ℂ) (k : Fin 2 → ℂ) (U : SmoothMatrix) : SmoothMatrix :=
  firstOrder (smoothChiralD sign)
    (((scalarSmoothQ⁻¹ : SmoothMatrixˣ) : SmoothMatrix) * trigSmoothMatrix (phaseNumerator sign k)) U

private theorem smoothMagnetic_cleared (k : Fin 2 → ℂ) (U : SmoothMatrix) :
    smoothMagneticFactor (-1) k ((scalarSmoothQ : SmoothMatrix)^2 * smoothMagneticFactor 1 k U) =
      trigSmoothMatrix (clearedMagneticCoefficient k 0) * smoothChiralD (-1) (smoothChiralD 1 U) +
      trigSmoothMatrix (clearedMagneticCoefficient k 1) * smoothChiralD 1 U +
      trigSmoothMatrix (clearedMagneticCoefficient k 2) * smoothChiralD (-1) U +
      trigSmoothMatrix (clearedMagneticCoefficient k 3) * U := by
  have h := cleared_factor_expansion (smoothChiralD 1) (smoothChiralD (-1))
    (smoothChiralD_add _) (smoothChiralD_mul _) scalarSmoothQ scalarSmoothQ_central
    (trigSmoothMatrix (phaseNumerator 1 k)) (trigSmoothMatrix (phaseNumerator (-1) k)) U
  change smoothMagneticFactor (-1) k ((scalarSmoothQ : SmoothMatrix)^2 * smoothMagneticFactor 1 k U) = _ at h
  rw [scalarSmoothQ_eq] at h
  simp only [← map_pow, ← map_mul, smoothChiralD_of_trig, ← map_add] at h
  rw [scalarSmoothQ_eq, ← map_pow]
  exact h

end PeriodicAcoustic.Remark030

namespace PeriodicAcoustic.Remark030

private def smoothEvalScalar (p : Position) : SmoothScalar →ₐ[ℂ] ℂ where
  toFun a := a.val p
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

@[simp] private theorem smoothEvalScalar_apply (p : Position) (a : SmoothScalar) :
    smoothEvalScalar p a = a.val p := rfl

private def smoothEvalMatrix (p : Position) : SmoothMatrix →ₐ[ℂ] MagneticMatrix :=
  (smoothEvalScalar p).mapMatrix

private def evalSmoothColumn (U : SmoothMatrix) : MagneticSection :=
  fun p i => (smoothEvalMatrix p U) i 0

private theorem evalSmoothColumn_add (U V : SmoothMatrix) :
    evalSmoothColumn (U+V) = evalSmoothColumn U + evalSmoothColumn V := by
  funext p i
  simp [evalSmoothColumn, map_add, Matrix.add_apply]

private theorem evalSmoothColumn_mul (A U : SmoothMatrix) (p : Position) :
    evalSmoothColumn (A*U) p = (smoothEvalMatrix p A).mulVec (evalSmoothColumn U p) := by
  funext i
  unfold evalSmoothColumn
  rw [map_mul]
  rfl

private def evalTrigMatrix (A : TrigonometricMatrix) (p : Position) : MagneticMatrix :=
  smoothEvalMatrix p (trigSmoothMatrix A)

private theorem evalSmoothQinv_mul (p : Position) (A : SmoothMatrix) :
    smoothEvalMatrix p (((scalarSmoothQ⁻¹ : SmoothMatrixˣ) : SmoothMatrix)*A) =
      (smoothQ.val p)⁻¹ • smoothEvalMatrix p A := by
  rw [map_mul]
  have h : smoothEvalMatrix p (((scalarSmoothQ⁻¹ : SmoothMatrixˣ) : SmoothMatrix)) =
      Matrix.diagonal (fun _ => (smoothQ.val p)⁻¹) := by
    apply Matrix.ext
    intro i l
    by_cases H : i=l <;> simp [smoothEvalMatrix,scalarSmoothQ,Matrix.scalar,
      H,smoothQinv]
  rw [h]
  ext i l
  simp [Matrix.diagonal_mul]

private theorem phaseNumerator_evaluate (s : ℂ) (k : Fin 2 → ℂ) (p : Position) :
    evalTrigMatrix (phaseNumerator s k) p =
      (-Complex.I) • (evalTrigMatrix (connectionNumerator 0) p +
        (s*Complex.I) • evalTrigMatrix (connectionNumerator 1) p) +
      (k 0 + s*Complex.I*k 1) • ((smoothQ.val p) • (1 : MagneticMatrix)) := by
  have hWeight : evalTrigMatrix scalarMagneticWeight p = (smoothQ.val p) • (1 : MagneticMatrix) := by
    apply Matrix.ext
    intro i l
    by_cases h : i=l <;> simp [evalTrigMatrix,smoothEvalMatrix,trigSmoothMatrix,
      trigSmoothScalar,scalarMagneticWeight,smoothQ,h]
  simp only [phaseNumerator, evalTrigMatrix, map_add, map_smul]
  rw [← show evalTrigMatrix scalarMagneticWeight p =
    smoothEvalMatrix p (trigSmoothMatrix scalarMagneticWeight) from rfl, hWeight]

private theorem smoothMagneticCoefficient_evaluate (s : ℂ) (k : Fin 2 → ℂ) (p : Position) :
    smoothEvalMatrix p (((scalarSmoothQ⁻¹ : SmoothMatrixˣ) : SmoothMatrix) *
      trigSmoothMatrix (phaseNumerator s k)) =
      (-Complex.I) • (magneticConnection 0 p + (s*Complex.I) • magneticConnection 1 p) +
      (k 0 + s*Complex.I*k 1) • (1 : MagneticMatrix) := by
  rw [evalSmoothQinv_mul]
  change (smoothQ.val p)⁻¹ • evalTrigMatrix (phaseNumerator s k) p = _
  rw [phaseNumerator_evaluate]
  have h (j : Fin 2) : magneticConnection j p =
      (smoothQ.val p)⁻¹ • evalTrigMatrix (connectionNumerator j) p := by
    rw [magneticConnection_eq_rational, smoothQ_apply]
    rfl
  rw [h 0,h 1]
  simp only [smul_add,smul_smul]
  rw [show (smoothQ.val p)⁻¹ * ((k 0 + s * Complex.I * k 1) * smoothQ.val p) =
    (k 0 + s * Complex.I * k 1) by
      rw [mul_comm (k 0 + s*Complex.I*k 1), ← mul_assoc,
        inv_mul_cancel₀ (smoothQ_ne_zero p),one_mul]]
  simp only [mul_comm,mul_left_comm,mul_assoc]

def freeChiralSection (sign : ℂ) (u : MagneticSection) : MagneticSection :=
  fun p => (-Complex.I) • (magneticSectionPartial 0 u p +
    (sign*Complex.I) • magneticSectionPartial 1 u p)

private theorem evalSmoothColumn_free (s : ℂ) (U : SmoothMatrix) :
    evalSmoothColumn (smoothChiralD s U) = freeChiralSection s (evalSmoothColumn U) := rfl

private theorem evalSmoothColumn_factor (s : ℂ) (k : Fin 2 → ℂ) (U : SmoothMatrix) :
    evalSmoothColumn (smoothMagneticFactor s k U) = magneticBlochFactor s k (evalSmoothColumn U) := by
  funext p
  simp only [smoothMagneticFactor,firstOrder,evalSmoothColumn_add,evalSmoothColumn_mul,
    evalSmoothColumn_free,smoothMagneticCoefficient_evaluate,magneticBlochFactor,
    freeChiralSection,covariantCoordinate,Pi.add_apply,
    Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,smul_add]
  abel

def magneticClearedDifferential (k : Fin 2 → ℂ) (u : MagneticSection) : MagneticSection :=
  fun p =>
    (evalTrigMatrix (clearedMagneticCoefficient k 0) p).mulVec (freeChiralSection (-1) (freeChiralSection 1 u) p) +
    (evalTrigMatrix (clearedMagneticCoefficient k 1) p).mulVec (freeChiralSection 1 u p) +
    (evalTrigMatrix (clearedMagneticCoefficient k 2) p).mulVec (freeChiralSection (-1) u p) +
    (evalTrigMatrix (clearedMagneticCoefficient k 3) p).mulVec (u p)

def squaredTextureWeightSection (u : MagneticSection) : MagneticSection :=
  fun p => ((textureNormSq p.1 p.2 : ℂ)^2) • u p

private theorem smoothQ_sq_evaluate (p : Position) :
    smoothEvalMatrix p ((scalarSmoothQ : SmoothMatrix)^2) =
      ((textureNormSq p.1 p.2 : ℂ)^2) • (1 : MagneticMatrix) := by
  rw [map_pow]
  have hq : smoothEvalMatrix p (scalarSmoothQ : SmoothMatrix) =
      (textureNormSq p.1 p.2 : ℂ) • (1 : MagneticMatrix) := by
    apply Matrix.ext
    intro i l
    by_cases H : i=l <;> simp [smoothEvalMatrix,scalarSmoothQ,Matrix.scalar,
      H,smoothQ_apply]
  rw [hq, ← Algebra.algebraMap_eq_smul_one, ← map_pow, Algebra.algebraMap_eq_smul_one]

private theorem evalSmoothColumn_weight (U : SmoothMatrix) :
    evalSmoothColumn ((scalarSmoothQ : SmoothMatrix)^2 * U) =
      squaredTextureWeightSection (evalSmoothColumn U) := by
  funext p
  rw [evalSmoothColumn_mul,smoothQ_sq_evaluate,Matrix.smul_mulVec,Matrix.one_mulVec]
  rfl

private def smoothSectionMatrix (u : MagneticSection) (hu : ∀ i, ContDiff ℝ ⊤ (fun p => u p i)) :
    SmoothMatrix :=
  fun i j => if j=0 then ⟨fun p => u p i, hu i⟩ else 0

private theorem evalSmoothColumn_section (u : MagneticSection)
    (hu : ∀ i, ContDiff ℝ ⊤ (fun p => u p i)) :
    evalSmoothColumn (smoothSectionMatrix u hu) = u := by
  funext p i
  simp [evalSmoothColumn,smoothSectionMatrix,smoothEvalMatrix]

/-- The literal differential product, with the exact finite-Fourier
coefficient matrices, on smooth physical sections. -/
theorem magneticClearedDifferential_eq_factorProduct (k : Fin 2 → ℂ) (u : MagneticSection)
    (hu : ∀ i, ContDiff ℝ ⊤ (fun p => u p i)) :
    magneticClearedDifferential k u =
      magneticBlochFactor (-1) k (squaredTextureWeightSection (magneticBlochFactor 1 k u)) := by
  let U := smoothSectionMatrix u hu
  have h := congrArg evalSmoothColumn (smoothMagnetic_cleared k U)
  simp only [evalSmoothColumn_add,evalSmoothColumn_factor,
    evalSmoothColumn_weight,evalSmoothColumn_section,U] at h
  funext p
  have hp := congrFun h p
  simp only [Pi.add_apply,evalSmoothColumn_mul,evalSmoothColumn_free,
    evalSmoothColumn_section] at hp
  exact hp.symm

/-- Literal pointwise principal matrix and its uniform lower bound. -/
theorem magneticCleared_principal_weight (k : Fin 2 → ℂ) (p : Position) :
    evalTrigMatrix (clearedMagneticCoefficient k 0) p =
      ((textureNormSq p.1 p.2 : ℂ)^2) • (1 : MagneticMatrix) ∧
      1 ≤ textureNormSq p.1 p.2 ^ 2 := by
  constructor
  · change evalTrigMatrix (scalarMagneticWeight^2) p = _
    unfold evalTrigMatrix
    rw [map_pow, ← scalarSmoothQ_eq]
    exact smoothQ_sq_evaluate p
  · nlinarith [textureNormSq_one_le p.1 p.2, sq_nonneg (textureNormSq p.1 p.2-1)]

theorem magneticCleared_coefficients_finite (k : Fin 2 → ℂ) (j : Fin 4) (i l : Fin 2) :
    ∃ a : Lattice →₀ ℂ, ∀ p, evalTrigMatrix (clearedMagneticCoefficient k j) p i l =
      ∑ n ∈ a.support, a n * character n p :=
  cleared_magnetic_coefficients_finite_fourier k j i l

end PeriodicAcoustic.Remark030
