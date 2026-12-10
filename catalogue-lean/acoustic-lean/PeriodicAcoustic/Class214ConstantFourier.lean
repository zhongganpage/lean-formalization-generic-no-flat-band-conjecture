import PeriodicAcoustic.Class214InverseTracePhysical
import PeriodicAcoustic.Class214DeterminantPhysical
import PeriodicAcoustic.Class39RepetitionFourier

/-! The nonlinear paths alter exactly their constant Fourier matrix. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped Matrix

namespace PeriodicAcoustic.Class214

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

open private integral_mFourier_eq from PeriodicAcoustic.Class39RepetitionFourier

private theorem entry_add_constant_fourierCoeff
    (A : Field) (hA : BoundedField A) (c : ℝ) (i j : Fin 3) (n : Index) :
    mFourierCoeff (fun x => ((A x i j + c : ℝ) : ℂ)) n =
      mFourierCoeff (fun x => (A x i j : ℂ)) n + if n = 0 then (c : ℂ) else 0 := by
  obtain ⟨b,hb⟩ := hA.bound
  have hm : Integrable (fun x : Cell => mFourier (-n) x) :=
    (mFourier (-n)).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi : Integrable (fun x : Cell => mFourier (-n) x * (A x i j : ℂ)) := by
    simpa only [mul_comm] using hm.bdd_mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable (hA.measurable i j)) (by simpa using hb i j)
  have hc : Integrable (fun x : Cell => mFourier (-n) x * (c : ℂ)) := hm.mul_const _
  simp only [mFourierCoeff,smul_eq_mul,Complex.ofReal_add,mul_add,integral_add hi hc]
  rw [integral_mul_const,integral_mFourier_eq]
  simp only [neg_eq_zero]
  split <;> simp

theorem inverseTraceField_fourierCoeff (A : Field) (hA : BoundedField A)
    (a b : ℝ) (t y : Fin 3) (s : ℝ) (i j : Fin 3) (n : Index) :
    mFourierCoeff (fun x => (inverseTraceField A a b t y s x i j : ℂ)) n =
      mFourierCoeff (fun x => (A x i j : ℂ)) n +
        if n = 0 then (↑(s*axialStiffnessField t 0 i j -
          inverseTraceSubtraction a b s * axialStiffnessField y 0 i j) : ℂ) else 0 := by
  have he (x : Cell) : inverseTraceField A a b t y s x i j =
      A x i j + (s*axialStiffnessField t 0 i j -
        inverseTraceSubtraction a b s * axialStiffnessField y 0 i j) := by
    simp only [inverseTraceField,affineField,axialStiffnessField]
    ring
  simp only [he]
  exact entry_add_constant_fourierCoeff A hA _ i j n

theorem determinantField_fourierCoeff (A : Field) (hA : BoundedField A)
    (P : Fin 3 → Fin 3 → ℝ) (hP : ∀ i j, P i j = P j i)
    (q : ℕ) (γ : ℝ) (t : Fin 3) (s : ℝ) (i j : Fin 3) (n : Index) :
    mFourierCoeff (fun x => (determinantField A P hP q γ t s x i j : ℂ)) n =
      mFourierCoeff (fun x => (A x i j : ℂ)) n +
        if n = 0 then (↑(s*axialStiffnessField t 0 i j + passiveScale q γ s*P i j) : ℂ) else 0 := by
  have he (x : Cell) : determinantField A P hP q γ t s x i j =
      A x i j + (s*axialStiffnessField t 0 i j + passiveScale q γ s*P i j) := by
    simp only [determinantField,affineField,constantTensor_field,axialStiffnessField]
    ring
  simp only [he]
  exact entry_add_constant_fourierCoeff A hA _ i j n

/-- The real constant Fourier matrix of the physical conductivity field. -/
def meanMatrix (A : Field) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => (mFourierCoeff (fun x => (A x i j : ℂ)) 0).re

private theorem axial_eq_projection (t i j : Fin 3) :
    axialStiffnessField t 0 i j = coordinateProjection t i j := by
  by_cases hi : i = t
  · subst i
    by_cases hj : j = t
    · subst j
      simp [axialStiffnessField,coordinateProjection]
    · simp [axialStiffnessField,coordinateProjection,Ne.symm hj,hj]
  · simp [axialStiffnessField,coordinateProjection,Matrix.diagonal_apply,hi]

/-- Actual mean of the inverse-trace path in the original lattice basis. -/
theorem inverseTraceField_meanMatrix (A : Field) (hA : BoundedField A)
    (a b : ℝ) (t y : Fin 3) (s : ℝ) :
    meanMatrix (inverseTraceField A a b t y s) =
      meanMatrix A + s • coordinateProjection t -
        inverseTraceSubtraction a b s • coordinateProjection y := by
  ext i j
  simp only [meanMatrix,inverseTraceField_fourierCoeff A hA,ite_true,Complex.add_re,Complex.ofReal_re,
    Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,axial_eq_projection]
  ring

/-- The inverse trace of the actual physical constant Fourier matrix is
preserved under the marked-axis spectral hypotheses on the original mean. -/
theorem inverseTraceField_mean_inverseTrace (A : Field) (hA : BoundedField A)
    (hM : IsUnit (meanMatrix A).det) (hSym : (meanMatrix A)ᵀ = meanMatrix A)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t y : Fin 3) (hty : t ≠ y) {s : ℝ} (hs : 0 ≤ s)
    (ht : ∀ i, meanMatrix A i t = (Pi.single t a : Fin 3 → ℝ) i)
    (hy : ∀ i, meanMatrix A i y = (Pi.single y b : Fin 3 → ℝ) i) :
    ((meanMatrix (inverseTraceField A a b t y s))⁻¹).trace = ((meanMatrix A)⁻¹).trace := by
  rw [inverseTraceField_meanMatrix A hA]
  exact inverseTrace_path_preserves_trace (meanMatrix A) hM hSym hty ha hb hs ht hy

/-- Actual mean of the determinant path in the original lattice basis. -/
theorem determinantField_meanMatrix (A : Field) (hA : BoundedField A)
    (P : Fin 3 → Fin 3 → ℝ) (hP : ∀ i j, P i j = P j i)
    (q : ℕ) (γ : ℝ) (t : Fin 3) (s : ℝ) :
    meanMatrix (determinantField A P hP q γ t s) =
      meanMatrix A + s • coordinateProjection t +
        passiveScale q γ s • (Matrix.of P) := by
  ext i j
  simp only [meanMatrix,determinantField_fourierCoeff A hA,ite_true,Complex.add_re,Complex.ofReal_re,
    Matrix.add_apply,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul,axial_eq_projection]
  ring

/-- The determinant of the actual physical mean is fixed. The marked
active/passive splitting is expressed by reindexing the lattice axes. -/
theorem determinantField_mean_determinant
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (e : Fin 3 ≃ ι ⊕ κ) (A : Field) (hA : BoundedField A)
    (P : Fin 3 → Fin 3 → ℝ) (hP : ∀ i j, P i j = P j i)
    (M : Matrix ι ι ℝ) (R : Matrix κ κ ℝ)
    (hM : M.PosDef) (hActive : Matrix.reindex e e (meanMatrix A) = Matrix.fromBlocks M 0 0 0)
    (hPassive : Matrix.reindex e e (Matrix.of P) = Matrix.fromBlocks 0 0 0 R)
    (t : Fin 3) (j : ι) (ht : e t = Sum.inl j) {s : ℝ} (hs : 0 ≤ s) :
    let v : ι → ℝ := Pi.single j 1
    let γ := v ⬝ᵥ (M⁻¹ *ᵥ v)
    (meanMatrix (determinantField A P hP (Fintype.card κ) γ t s)).det =
      (meanMatrix (determinantField A P hP (Fintype.card κ) γ t 0)).det := by
  let v : ι → ℝ := Pi.single j 1
  let γ := v ⬝ᵥ (M⁻¹ *ᵥ v)
  let E := Matrix.reindex e e (coordinateProjection t)
  let U (s : ℝ) := Matrix.replicateCol Unit (s • v)
  let V := Matrix.replicateRow Unit v
  have hIndex (i : ι ⊕ κ) : e.symm i = t ↔ i = Sum.inl j := by
    constructor
    · intro h
      rw [← ht,← h,e.apply_symm_apply]
    · intro h
      rw [h,← ht,e.symm_apply_apply]
  have hProj (r : ℝ) : r • E = Matrix.fromBlocks (U r*V) 0 0 0 := by
    ext i l
    have he' (i' l' : ι ⊕ κ) : E i' l' = if i' = Sum.inl j ∧ l' = Sum.inl j then 1 else 0 := by
      change coordinateProjection t (e.symm i') (e.symm l') = _
      rw [← axial_eq_projection]
      simp only [axialStiffnessField,hIndex]
      split <;> simp_all
    rcases i with i | i <;> rcases l with l | l
    all_goals
      simp only [Matrix.smul_apply,he',Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.zero_apply,
        Sum.inl.injEq,Sum.inr_ne_inl,false_and,and_false,ite_false,smul_zero]
    unfold U V v
    simp only [Matrix.mul_apply,Fintype.sum_unique,Matrix.replicateCol_apply,
      Matrix.replicateRow_apply,Pi.smul_apply,smul_eq_mul]
    by_cases hi : i = j <;> by_cases hl : l = j <;> simp [hi,hl,Pi.single_eq_of_ne]
  let q := Fintype.card κ
  have hRepr (r : ℝ) :
      Matrix.reindex e e (meanMatrix (determinantField A P hP q γ t r)) =
        Matrix.fromBlocks (M+U r*V) 0 0 (passiveScale q γ r • R) := by
    rw [determinantField_meanMatrix A hA]
    change Matrix.reindex e e (meanMatrix A) + r • E +
      passiveScale q γ r • Matrix.reindex e e (Matrix.of P) = _
    rw [hActive,hPassive,hProj,Matrix.fromBlocks_smul,Matrix.fromBlocks_add,Matrix.fromBlocks_add]
    simp
  have hv : v ≠ 0 := by
    intro h
    have hh := congrFun h j
    simp [v] at hh
  change (meanMatrix (determinantField A P hP q γ t s)).det =
    (meanMatrix (determinantField A P hP q γ t 0)).det
  rw [← Matrix.det_reindex_self e (meanMatrix _),← Matrix.det_reindex_self e (meanMatrix
    (determinantField A P hP q γ t 0)),hRepr,hRepr]
  have hp : passiveScale q γ 0 = 1 := by simp [passiveScale]
  simp only [U,zero_smul,Matrix.replicateCol_zero,Matrix.zero_mul,add_zero,hp,one_smul]
  exact determinant_path_of_posDef M R v hM hv hs

end PeriodicAcoustic.Class214
