import PeriodicAcoustic.Class70FiniteFourierShape
import PeriodicAcoustic.Class49
import PeriodicAcoustic.Class69VariationalModulus
import PeriodicAcoustic.SmoothPeriodicScalar

/-! The actual Class 49 axial coefficient with a moving diagonal
transverse shape and its marked rectangular modulus. -/

noncomputable section

open UnitAddTorus Matrix
open scoped BigOperators Matrix ContDiff Interval

namespace PeriodicAcoustic.Class70

def class49LayeredShape (η : ℝ) (t : UnitAddCircle) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1+η*(fourier 1 t).re,1-η*(fourier 1 t).re]

def class49MovingShapeField (η d ν : ℝ) : Field :=
  stretchedLayeredMatchedField Class49.alpha (fun _ => 1) (fun _ _ => 0)
    (class49LayeredShape η) d ν 0

def class49MovingTransverseBlock (η d ν : ℝ) (x : Cell) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => class49MovingShapeField η d ν x i.succ j.succ

theorem class49MovingShapeField_axial (η d ν : ℝ) (x : Cell) :
    class49MovingShapeField η d ν x 0 0 = Class49.alpha x := by
  simpa only [class49MovingShapeField,Pi.zero_apply,add_zero] using
    stretchedLayeredMatchedField_axial Class49.alpha (fun _ => 1) (fun _ _ => 0)
      (class49LayeredShape η) d ν 0 (fun _ => one_ne_zero) x

theorem fourier_one_re_real (t : ℝ) :
    (fourier 1 (t : UnitAddCircle)).re = Real.cos (2*Real.pi*t) := by
  rw [fourier_coe_apply]
  have he : 2*(Real.pi : ℂ)*Complex.I*((1 : ℤ) : ℂ)*(t : ℂ)/(1 : ℝ) =
      ((2*Real.pi*t : ℝ) : ℂ)*Complex.I := by push_cast; ring
  rw [he,Complex.exp_ofReal_mul_I_re]

theorem class49MovingTransverseBlock_eq (η d ν : ℝ) (x : Cell) :
    class49MovingTransverseBlock η d ν x = (d^2*(Class49.alpha x+ν)) • class49LayeredShape η (x 0) := by
  ext i j
  simp only [class49MovingTransverseBlock,class49MovingShapeField,stretchedLayeredMatchedField,
    Fin.cases_succ,layeredBlock,Pi.zero_apply,Fin.succ_ne_zero,false_and,ite_false,sub_zero,add_zero,
    div_one,Matrix.smul_apply,smul_eq_mul]
  ring

private theorem class49Alpha_pos (x : Cell) : 0 < Class49.alpha x := by
  have h := Class49.elliptic x (![1,0,0] : Fin 3 → ℝ)
  have h' : (1/50 : ℝ) ≤ Class49.alpha x := by
    simpa [Fin.sum_univ_succ,Class49.field_axial] using h
  exact (by norm_num : (0 : ℝ) < 1/50).trans_le h'

private theorem layeredShape_positive_entries (η t : ℝ) (hη : |η| < 1) :
    0 < 1+η*Real.cos (2*Real.pi*t) ∧ 0 < 1-η*Real.cos (2*Real.pi*t) := by
  have h : |η*Real.cos (2*Real.pi*t)| < 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans_lt hη
  constructor <;> linarith only [(abs_lt.mp h).1,(abs_lt.mp h).2]

/-- The inverse physical transverse tensor is conformal to the marked
constant rectangular metric at each frozen real axial slice. -/
theorem class49MovingTransverseBlock_inverse_conformal
    (η d ν t y z : ℝ) (hη : |η| < 1) (hd : 0 < d) (hν : 0 ≤ ν) :
    let x := torusProjection ![t,y,z]
    let k := d^2*(Class49.alpha x+ν)
    0 < k ∧
      k • (class49MovingTransverseBlock η d ν x)⁻¹ =
        Matrix.diagonal ![(1+η*Real.cos (2*Real.pi*t))⁻¹,(1-η*Real.cos (2*Real.pi*t))⁻¹] := by
  intro x k
  let p := 1+η*Real.cos (2*Real.pi*t)
  let q := 1-η*Real.cos (2*Real.pi*t)
  obtain ⟨hp,hq⟩ := layeredShape_positive_entries η t hη
  have hk : 0 < k := mul_pos (sq_pos_of_pos hd) (add_pos_of_pos_of_nonneg (class49Alpha_pos x) hν)
  have hB : class49MovingTransverseBlock η d ν x = Matrix.diagonal ![k*p,k*q] := by
    rw [class49MovingTransverseBlock_eq]
    have ht : (fourier 1 (x 0)).re = Real.cos (2*Real.pi*t) := fourier_one_re_real t
    change k • class49LayeredShape η (x 0) = _
    rw [class49LayeredShape,ht]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [p,q]
  have hInv : (class49MovingTransverseBlock η d ν x)⁻¹ =
      Matrix.diagonal ![(k*p)⁻¹,(k*q)⁻¹] := by
    apply Matrix.inv_eq_right_inv
    rw [hB,Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j
    · exact mul_inv_cancel₀ (mul_pos hk hp).ne'
    · rfl
    · rfl
    · exact mul_inv_cancel₀ (mul_pos hk hq).ne'
  refine ⟨hk,?_⟩
  rw [hInv]
  ext i j
  fin_cases i <;> fin_cases j
  · change k*(k*p)⁻¹ = p⁻¹
    field_simp [hk.ne',hp.ne']
  · simp
  · simp
  · change k*(k*q)⁻¹ = q⁻¹
    field_simp [hk.ne',hq.ne']

/-- The explicit slice ratio is the least marked conformal energy of
the constant representative of the physical inverse transverse metric. -/
theorem class49MovingShape_markedModulus (η t : ℝ) (hη : |η| < 1) :
    IsLeast (Set.range (Class69.productMarkedEnergy
      (fun _ => (Real.sqrt (1+η*Real.cos (2*Real.pi*t)))⁻¹)
      (fun _ => (Real.sqrt (1-η*Real.cos (2*Real.pi*t)))⁻¹)))
      (literalLayeredShapeRatio η t) := by
  let a := 1+η*Real.cos (2*Real.pi*t)
  let b := 1-η*Real.cos (2*Real.pi*t)
  let p (_ : ℝ) := (Real.sqrt a)⁻¹
  let q (_ : ℝ) := (Real.sqrt b)⁻¹
  obtain ⟨ha,hb⟩ := layeredShape_positive_entries η t hη
  have hp (x : ℝ) : 0 < p x := inv_pos.mpr (Real.sqrt_pos.mpr ha)
  have hq (y : ℝ) : 0 < q y := inv_pos.mpr (Real.sqrt_pos.mpr hb)
  have hRatio : (∫ y : ℝ in 0..1, q y)/(∫ x : ℝ in 0..1, p x) =
      literalLayeredShapeRatio η t := by
    simp only [p,q,intervalIntegral.integral_const,sub_zero,one_smul,literalLayeredShapeRatio]
    change (Real.sqrt b)⁻¹/(Real.sqrt a)⁻¹ = Real.sqrt (a/b)
    rw [Real.sqrt_div ha.le,inv_div_inv]
  change IsLeast (Set.range (Class69.productMarkedEnergy p q)) _
  rw [← hRatio]
  exact ⟨Class69.productMarkedEnergy_attained p q contDiff_const hp (fun _ => rfl),
    fun _ h => by
      obtain ⟨φ,rfl⟩ := h
      exact Class69.productMarkedEnergy_lower p q continuous_const continuous_const hp hq φ⟩

theorem class49MovingShape_markedModulus_ne (η : ℝ) (hη : |η| < 1) (hη₀ : η ≠ 0) :
    literalLayeredShapeRatio η 0 ≠ literalLayeredShapeRatio η (1/4) :=
  literalLayeredShapeRatio_ne η hη hη₀

end PeriodicAcoustic.Class70
