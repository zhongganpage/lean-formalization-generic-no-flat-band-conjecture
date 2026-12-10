import PeriodicAcoustic.Class44ProductMetricObstruction
import PeriodicAcoustic.Class41LayeredExampleProfiles

/-! A literal Class 44 finite Fourier example with the Class 41 axial
winding and two independently varying transverse factors. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff

namespace PeriodicAcoustic.Class44

open Class31 Class37 Class41 Class43

/-- The two-cosine transverse block and the positive literal Class 41
wound axial entry, with unit coefficient in the last direction. -/
def productExampleField (N : ℕ) : Field := fun x i j =>
  if i = j then
    ![layeredExampleAxialProfile N x,
      productExampleTransverseProfile (x 1)*productExampleTransverseProfile (x 2),1] i
  else 0

theorem productExampleTransverseProfile_smooth :
    ContDiff ℝ ∞ (fun x : ℝ => productExampleTransverseProfile (x : UnitAddCircle)) := by
  simp_rw [productExampleTransverseProfile_lift]
  fun_prop

theorem productExampleTransverseProfile_floor (x : UnitAddCircle) :
    1 ≤ productExampleTransverseProfile x :=
  layeredExampleTransverseProfile_floor ![0,0,x]

private theorem productExampleTransverseProfile_mode (j : Fin 3) (x : Cell) :
    productExampleTransverseProfile (x j) = 2+(mFourier (Pi.single j 1) x).re := by
  simp only [productExampleTransverseProfile_fourier, mFourier,
    ContinuousMap.coe_mk, Fin.prod_univ_three]
  fin_cases j <;> simp

/-- Every entry of the literal two-transverse-factor example is a real
finite Fourier function, for every winding label. -/
theorem productExampleField_finiteRealFourier (N : ℕ) (i j : Fin 3) :
    FiniteRealFourier (fun x => productExampleField N x i j) := by
  have hf (k : Fin 3) : FiniteRealFourier (fun x : Cell => productExampleTransverseProfile (x k)) := by
    simp only [productExampleTransverseProfile_mode]
    exact (FiniteRealFourier.const 2).add (FiniteRealFourier.cosMode (Pi.single k 1))
  by_cases hij : i = j
  · subst j
    fin_cases i
    · exact layeredExampleField_finiteRealFourier N 0 0
    · exact (hf 1).mul (hf 2)
    · exact FiniteRealFourier.const 1
  · simpa only [productExampleField, ite_eq_right hij] using FiniteRealFourier.const 0

theorem productExampleField_elliptic (N : ℕ) : RealElliptic (productExampleField N) 1 := by
  intro x v
  have hA : (1 : ℝ) ≤ layeredExampleAxialProfile N x :=
    (by norm_num : (1:ℝ) ≤ 13/6).trans (layeredExampleAxialProfile_floor N x)
  have hB : 1 ≤ productExampleTransverseProfile (x 1)*productExampleTransverseProfile (x 2) :=
    one_le_mul_of_one_le_of_one_le (productExampleTransverseProfile_floor _)
      (productExampleTransverseProfile_floor _)
  have hA' := mul_le_mul_of_nonneg_right hA (sq_nonneg (v 0))
  have hB' := mul_le_mul_of_nonneg_right hB (sq_nonneg (v 1))
  simp [productExampleField, Fin.sum_univ_three, ← pow_two]
  linarith

/-- The tensor is in the exact Cartesian winding form of the Class 44
theorem, with the same axial Fourier reference and envelope as in
the Class 41 literal example. -/
theorem productExampleField_eq_stationaryField (N : ℕ) :
    productExampleField N = stationaryField
      (fun x => axialProfile layeredExampleReferenceAxial x * layeredExampleReferenceLayer (x 2) +
        layeredExampleFastProfile (fastCirclePoint x (N • x 1)))
      (productTransverseMatrix productExampleTransverseProfile productExampleTransverseProfile (fun _ => 1)) 0 := by
  funext x i j
  let M := productTransverseMatrix productExampleTransverseProfile productExampleTransverseProfile
    (fun _ => 1) (transversePoint x)
  change productExampleField N x i j = paddedTransverseMatrix
    (axialProfile layeredExampleReferenceAxial x * layeredExampleReferenceLayer (x 2) +
      layeredExampleFastProfile (fastCirclePoint x (N • x 1))) M i j
  rw [← layeredExampleAxialProfile_eq_winding]
  refine Fin.cases (fun j => ?_) (fun i j => ?_) i j
  · refine Fin.cases ?_ (fun j => ?_) j
    · rw [paddedTransverseMatrix_zero_zero]
      rfl
    · rw [paddedTransverseMatrix_zero_succ]
      simp [productExampleField, Ne.symm (Fin.succ_ne_zero j)]
  · refine Fin.cases ?_ (fun j => ?_) j
    · rw [paddedTransverseMatrix_succ_zero]
      simp [productExampleField, Fin.succ_ne_zero i]
    · rw [paddedTransverseMatrix_succ_succ]
      fin_cases i <;> fin_cases j <;> rfl

end PeriodicAcoustic.Class44

