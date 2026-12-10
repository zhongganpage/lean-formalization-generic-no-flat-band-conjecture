import PeriodicAcoustic.ComplexFourierRows
import PeriodicAcoustic.Class56CutoffArithmetic

/-! Physical normalized kernel rows for a finite Fourier axial coefficient
and an arbitrary constant symmetric transverse matrix. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class60

attribute [local instance] circleHaarMeasureSpace

/-- Keep the axial entry of a finite Fourier tensor and use the prescribed
constant transverse matrix. -/
def stationaryTensor (A : TrigTensor) (C : Fin 2 → Fin 2 → ℝ)
    (hC : ∀ i j, C i j = C j i) : TrigTensor where
  frequencies := A.frequencies
  background i j :=
    Fin.cases (Fin.cases (A.background 0 0) (fun _ => 0) j)
      (fun i => Fin.cases 0 (C i) j) i
  amplitude g i j := if i = 0 ∧ j = 0 then A.amplitude g 0 0 else 0
  background_symm := by
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j <;> rfl
    · refine Fin.cases ?_ (fun j => ?_) j
      · rfl
      · exact hC i j
  amplitude_symm := by
    intro g hg i j
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]

@[simp]
theorem stationaryTensor_field_axial (A : TrigTensor) (C : Fin 2 → Fin 2 → ℝ)
    (hC : ∀ i j, C i j = C j i) (x : Cell) :
    (stationaryTensor A C hC).field x 0 0 = A.field x 0 0 := by
  simp [TrigTensor.field, stationaryTensor]

@[simp]
theorem stationaryTensor_field_transverse (A : TrigTensor) (C : Fin 2 → Fin 2 → ℝ)
    (hC : ∀ i j, C i j = C j i) (x : Cell) (i j : Fin 2) :
    (stationaryTensor A C hC).field x i.succ j.succ = C i j := by
  simp [TrigTensor.field, stationaryTensor]

@[simp]
theorem stationaryTensor_field_axial_transverse (A : TrigTensor) (C : Fin 2 → Fin 2 → ℝ)
    (hC : ∀ i j, C i j = C j i) (x : Cell) (i : Fin 2) :
    (stationaryTensor A C hC).field x 0 i.succ = 0 := by
  simp [TrigTensor.field, stationaryTensor]

@[simp]
theorem stationaryTensor_field_transverse_axial (A : TrigTensor) (C : Fin 2 → Fin 2 → ℝ)
    (hC : ∀ i j, C i j = C j i) (x : Cell) (i : Fin 2) :
    (stationaryTensor A C hC).field x i.succ 0 = 0 := by
  simp [TrigTensor.field, stationaryTensor]

@[simp]
theorem stationaryTensor_coefficient_axial (A : TrigTensor) (C : Fin 2 → Fin 2 → ℝ)
    (hC : ∀ i j, C i j = C j i) (q : Index) :
    (stationaryTensor A C hC).coefficient q 0 0 = A.coefficient q 0 0 := by
  simp [TrigTensor.coefficient, stationaryTensor]

@[simp]
theorem stationaryTensor_coefficient_transverse (A : TrigTensor) (C : Fin 2 → Fin 2 → ℝ)
    (hC : ∀ i j, C i j = C j i) (q : Index) (i j : Fin 2) :
    (stationaryTensor A C hC).coefficient q i.succ j.succ = if q = 0 then (C i j : ℂ) else 0 := by
  classical
  by_cases hq : q = 0 <;> simp [TrigTensor.coefficient, stationaryTensor, hq]

@[simp]
theorem stationaryTensor_coefficient_axial_transverse (A : TrigTensor) (C : Fin 2 → Fin 2 → ℝ)
    (hC : ∀ i j, C i j = C j i) (q : Index) (i : Fin 2) :
    (stationaryTensor A C hC).coefficient q 0 i.succ = 0 := by
  classical
  by_cases hq : q = 0 <;> simp [TrigTensor.coefficient, stationaryTensor, hq]

@[simp]
theorem stationaryTensor_coefficient_transverse_axial (A : TrigTensor) (C : Fin 2 → Fin 2 → ℝ)
    (hC : ∀ i j, C i j = C j i) (q : Index) (i : Fin 2) :
    (stationaryTensor A C hC).coefficient q i.succ 0 = 0 := by
  classical
  by_cases hq : q = 0 <;> simp [TrigTensor.coefficient, stationaryTensor, hq]

def normalizedAxialComplexMomentum (a θ : ℝ) (n : ℤ) : ℂ :=
  ((n : ℝ) + a : ℝ) + (θ : ℂ) * Complex.I

def normalizedStationaryPhase (a θ : ℝ) (β : Fin 2 → ℝ) : Fin 3 → ℂ :=
  Fin.cons ((2 * Real.pi : ℝ) * normalizedAxialComplexMomentum a θ 0)
    (fun j => ((2 * Real.pi * β j : ℝ) : ℂ))

def stationaryTransverseMomentum (β : Fin 2 → ℝ) (n : Fin 2 → ℤ) (j : Fin 2) : ℝ :=
  (n j : ℝ) + β j

def stationaryTransverseEnergy (C : Fin 2 → Fin 2 → ℝ) (β : Fin 2 → ℝ)
    (n : Fin 2 → ℤ) : ℝ :=
  ∑ i, ∑ j, stationaryTransverseMomentum β n i * C i j * stationaryTransverseMomentum β n j

def normalizedStationaryAxialEntry (A : TrigTensor) (a θ : ℝ) (n m : Index) : ℂ :=
  normalizedAxialComplexMomentum a θ (n 0) * A.coefficient (n - m) 0 0 *
    normalizedAxialComplexMomentum a θ (m 0)

private def normalizedStationaryMomentum (a θ : ℝ) (β : Fin 2 → ℝ) (n : Index) : Fin 3 → ℂ :=
  Fin.cons (normalizedAxialComplexMomentum a θ (n 0))
    (fun j => (stationaryTransverseMomentum β (Fin.tail n) j : ℂ))

private theorem complexMomentum_normalizedStationary (a θ : ℝ) (β : Fin 2 → ℝ) (n : Index)
    (i : Fin 3) : complexMomentum (normalizedStationaryPhase a θ β) n i =
      ((2 * Real.pi : ℝ) : ℂ) * normalizedStationaryMomentum a θ β n i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [complexMomentum, normalizedStationaryPhase, normalizedStationaryMomentum,
      normalizedAxialComplexMomentum]
    ring
  · simp [complexMomentum, normalizedStationaryPhase, normalizedStationaryMomentum,
      stationaryTransverseMomentum, Fin.tail]
    ring

/-- The normalized transverse energy is the complete constant quadratic
form, including the off-diagonal coefficients of `C`. -/
theorem stationaryTensor_complexBlochEntry (A : TrigTensor) (C : Fin 2 → Fin 2 → ℝ)
    (hC : ∀ i j, C i j = C j i) (a θ : ℝ) (β : Fin 2 → ℝ) (n m : Index) :
    (stationaryTensor A C hC).complexBlochEntry (normalizedStationaryPhase a θ β) n m =
      (Class56.physicalScale : ℂ) *
        (normalizedStationaryAxialEntry A a θ n m +
          if n = m then (stationaryTransverseEnergy C β (Fin.tail n) : ℂ) else 0) := by
  unfold TrigTensor.complexBlochEntry
  simp only [complexMomentum_normalizedStationary]
  have hf (i j : Fin 3) :
      ((2 * Real.pi : ℝ) : ℂ) * normalizedStationaryMomentum a θ β n i *
        (stationaryTensor A C hC).coefficient (n - m) i j *
          (((2 * Real.pi : ℝ) : ℂ) * normalizedStationaryMomentum a θ β m j) =
      (Class56.physicalScale : ℂ) *
        (normalizedStationaryMomentum a θ β n i *
          (stationaryTensor A C hC).coefficient (n - m) i j *
          normalizedStationaryMomentum a θ β m j) := by
    unfold Class56.physicalScale
    push_cast
    ring
  simp only [hf, ← Finset.mul_sum]
  congr 1
  by_cases hnm : n = m
  · subst m
    simp only [Fin.sum_univ_succ, normalizedStationaryMomentum, Fin.cons_zero, Fin.cons_succ,
      stationaryTensor_coefficient_axial, stationaryTensor_coefficient_transverse,
      stationaryTensor_coefficient_axial_transverse, stationaryTensor_coefficient_transverse_axial,
      normalizedStationaryAxialEntry, sub_self, ite_true, mul_zero, zero_mul,
      Finset.sum_const_zero, zero_add, add_zero, stationaryTransverseEnergy]
    push_cast
    rfl
  · have hq : n - m ≠ 0 := sub_ne_zero.mpr hnm
    simp only [Fin.sum_univ_succ, normalizedStationaryMomentum, Fin.cons_zero, Fin.cons_succ,
      stationaryTensor_coefficient_axial, stationaryTensor_coefficient_transverse,
      stationaryTensor_coefficient_axial_transverse, stationaryTensor_coefficient_transverse_axial,
      normalizedStationaryAxialEntry, hnm, hq, ite_false, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero]

set_option maxHeartbeats 700000 in
/-- The exact normalized row of a physical weak-kernel vector, with a
real transverse free diagonal and a finite axial residual. -/
theorem stationaryTensor_normalized_kernel_row (A : TrigTensor) (C : Fin 2 → Fin 2 → ℝ)
    (hC : ∀ i j, C i j = C j i) (a θ e : ℝ) (β : Fin 2 → ℝ) (u : formGraph 0)
    (hu : complexFormPencil (stationaryTensor A C hC).field
      (stationaryTensor A C hC).boundedField (Class56.physicalScale * e)
      (normalizedStationaryPhase a θ β) u = 0) (n : Index) :
    (∑ m ∈ (stationaryTensor A C hC).outgoing n,
        normalizedStationaryAxialEntry A a θ n m * mFourierCoeff (formGraphValue 0 u) m) +
      ((stationaryTransverseEnergy C β (Fin.tail n) - e : ℝ) : ℂ) *
        mFourierCoeff (formGraphValue 0 u) n = 0 := by
  let D := stationaryTensor A C hC
  have hScale : (Class56.physicalScale : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr Class56.physicalScale_pos.ne'
  have h := D.complexFourierRow_of_kernel _ _ u hu n
  let f (m : Index) := mFourierCoeff (formGraphValue 0 u) m
  let d : ℂ := stationaryTransverseEnergy C β (Fin.tail n)
  change (∑ m ∈ D.outgoing n, D.complexBlochEntry (normalizedStationaryPhase a θ β) n m * f m) =
    ((Class56.physicalScale * e : ℝ) : ℂ) * f n at h
  have hm (m : Index) : D.complexBlochEntry (normalizedStationaryPhase a θ β) n m * f m =
      (Class56.physicalScale : ℂ) *
        (normalizedStationaryAxialEntry A a θ n m * f m + (if n = m then d else 0) * f m) := by
    rw [stationaryTensor_complexBlochEntry]
    change (Class56.physicalScale : ℂ) *
      (normalizedStationaryAxialEntry A a θ n m + (if n = m then d else 0)) * f m = _
    ring
  simp only [hm, ← Finset.mul_sum, Complex.ofReal_mul, mul_assoc] at h
  have hd : n ∈ D.outgoing n := Finset.mem_insert_self _ _
  have hh := mul_left_cancel₀ hScale h
  have hDiag : (∑ m ∈ D.outgoing n, (if n = m then d else 0) * f m) = d * f n := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, hd, ite_true]
  rw [Finset.sum_add_distrib, hDiag] at hh
  change (∑ m ∈ D.outgoing n, normalizedStationaryAxialEntry A a θ n m * f m) +
    ((stationaryTransverseEnergy C β (Fin.tail n) - e : ℝ) : ℂ) * f n = 0
  rw [Complex.ofReal_sub]
  linear_combination hh

end PeriodicAcoustic.Class60
