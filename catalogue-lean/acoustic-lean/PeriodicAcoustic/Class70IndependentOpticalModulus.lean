import PeriodicAcoustic.Class70IndependentOpticalField
import PeriodicAcoustic.Class69VariationalModulus

/-! The actual product metric in each independent-profile slice and
the factor in its marked conformal modulus contributed by axial layering. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped ContDiff Interval Matrix

namespace PeriodicAcoustic.Class70

def independentAxisLengthFactor (b u : Fin 2 → UnitAddCircle → ℝ) (N : ℕ)
    (t : UnitAddCircle) (j : Fin 2) (y : ℝ) : ℝ :=
  (Real.sqrt (b j (N • t)*u j y))⁻¹

def independentMarkedModulus (b u : Fin 2 → UnitAddCircle → ℝ) (N : ℕ)
    (t : UnitAddCircle) : ℝ :=
  (independentOpticalLength u 1/independentOpticalLength u 0) *
    Real.sqrt (b 0 (N • t)/b 1 (N • t))

theorem independentProfile_transverseInverse_conformal
    (α : Cell → ℝ) (b u : Fin 2 → UnitAddCircle → ℝ) (N : ℕ)
    (hα : ∀ x, 0 < α x) (hb : ∀ i t, 0 < b i t) (hu : ∀ i y, 0 < u i y) (x : Cell) :
    α x • ((Matrix.of (independentProfileField α b u N x)).submatrix Fin.succ Fin.succ)⁻¹ =
      Matrix.diagonal (fun j : Fin 2 => (b j (N • x 0)*u j (x j.succ))⁻¹) := by
  let d (j : Fin 2) := b j (N • x 0)*u j (x j.succ)
  let M := (Matrix.of (independentProfileField α b u N x)).submatrix Fin.succ Fin.succ
  have hM : M = Matrix.diagonal (fun j => α x*d j) := by
    ext i j
    change (Matrix.diagonal (fun k : Fin 3 => Fin.cases (α x)
      (fun l => α x*b l (N • x 0)*u l (x l.succ)) k)) i.succ j.succ =
        (Matrix.diagonal (fun l => α x*d l)) i j
    by_cases h : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq,Fin.cases_succ,d]
      ring
    · rw [Matrix.diagonal_apply_ne _ (fun he => h (Fin.succ_inj.mp he)),Matrix.diagonal_apply_ne _ h]
  have hd (j : Fin 2) : 0 < d j := mul_pos (hb j _) (hu j _)
  have hMinv : M⁻¹ = Matrix.diagonal (fun j => (α x*d j)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [hM,Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst j
      simpa only [Matrix.diagonal_apply_eq,Matrix.one_apply_eq] using
        mul_inv_cancel₀ (mul_pos (hα x) (hd i)).ne'
    · simp only [Matrix.diagonal_apply_ne _ h,Matrix.one_apply_ne h]
  change α x • M⁻¹ = Matrix.diagonal (fun j => (d j)⁻¹)
  rw [hMinv]
  ext i j
  by_cases h : i = j
  · subst j
    simp only [Matrix.smul_apply,Matrix.diagonal_apply_eq,smul_eq_mul]
    field_simp [(hα x).ne',(hd i).ne']
  · simp only [Matrix.smul_apply,Matrix.diagonal_apply_ne _ h,smul_zero]

theorem independentAxisLengthFactor_integral
    (b u : Fin 2 → UnitAddCircle → ℝ) (N : ℕ) (t : UnitAddCircle) (j : Fin 2)
    (hb : 0 < b j (N • t)) (hu : ∀ y, 0 < u j y) :
    (∫ y in (0:ℝ)..1, independentAxisLengthFactor b u N t j y) =
      (Real.sqrt (b j (N • t)))⁻¹*independentOpticalLength u j := by
  have he (y : ℝ) : independentAxisLengthFactor b u N t j y =
      (Real.sqrt (b j (N • t)))⁻¹ * Real.sqrt (1/u j y) := by
    unfold independentAxisLengthFactor
    rw [Real.sqrt_mul hb.le,Real.sqrt_div zero_le_one,Real.sqrt_one,one_div]
    field_simp [(Real.sqrt_pos.mpr hb).ne',(Real.sqrt_pos.mpr (hu y)).ne']
  simp only [he,intervalIntegral.integral_const_mul,independentOpticalLength,opticalLength]

theorem independentMarkedModulus_isLeast
    (b u : Fin 2 → UnitAddCircle → ℝ) (N : ℕ) (t : UnitAddCircle)
    (hb : ∀ i x, 0 < b i x) (hu : ∀ i x, 0 < u i x)
    (hSmooth : ∀ j, ContDiff ℝ ∞ (fun y : ℝ => u j y)) :
    IsLeast (Set.range (Class69.productMarkedEnergy (independentAxisLengthFactor b u N t 0)
      (independentAxisLengthFactor b u N t 1))) (independentMarkedModulus b u N t) := by
  let p := independentAxisLengthFactor b u N t 0
  let q := independentAxisLengthFactor b u N t 1
  have hPos (j : Fin 2) (y : ℝ) : 0 < independentAxisLengthFactor b u N t j y :=
    inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos (hb j _) (hu j _)))
  have hS (j : Fin 2) : ContDiff ℝ ∞ (independentAxisLengthFactor b u N t j) := by
    have hp (y : ℝ) : 0 < b j (N • t)*u j y := mul_pos (hb j _) (hu j _)
    exact (((contDiff_const.mul (hSmooth j)).sqrt (fun y => (hp y).ne'))).inv
      (fun y => (Real.sqrt_pos.mpr (hp y)).ne')
  have hPer : Function.Periodic p 1 := by
    intro y
    change (Real.sqrt (b 0 (N • t)*u 0 (((y+1 : ℝ) : UnitAddCircle))))⁻¹ = _
    rw [AddCircle.coe_add,AddCircle.coe_period,add_zero]
    rfl
  have hL (j : Fin 2) : 0 < independentOpticalLength u j :=
    opticalLength_pos _ _ (hSmooth j).continuous continuous_const (fun y => hu j y) (fun _ => zero_lt_one)
  have hRatio : (∫ y in (0:ℝ)..1, q y)/(∫ x in (0:ℝ)..1, p x) =
      independentMarkedModulus b u N t := by
    simp only [q,p,independentAxisLengthFactor_integral b u N t _ (hb _ _) (hu _),
      independentMarkedModulus,Real.sqrt_div (hb 0 _).le]
    field_simp [(Real.sqrt_pos.mpr (hb 0 _)).ne',(Real.sqrt_pos.mpr (hb 1 _)).ne',(hL 0).ne']
  change IsLeast (Set.range (Class69.productMarkedEnergy p q)) _
  rw [← hRatio]
  exact ⟨Class69.productMarkedEnergy_attained p q (hS 0) (hPos 0) hPer,
    fun _ ha => by
      obtain ⟨φ,rfl⟩ := ha
      exact Class69.productMarkedEnergy_lower p q (hS 0).continuous (hS 1).continuous
        (hPos 0) (hPos 1) φ⟩

theorem independentMarkedModulus_ne
    (b u : Fin 2 → UnitAddCircle → ℝ) (N : ℕ)
    (t s : UnitAddCircle) (hb : ∀ i x, 0 < b i x) (hu : ∀ i x, 0 < u i x)
    (hU : ∀ j, Continuous (fun y : ℝ => u j y))
    (h : b 0 (N • t)/b 1 (N • t) ≠ b 0 (N • s)/b 1 (N • s)) :
    independentMarkedModulus b u N t ≠ independentMarkedModulus b u N s := by
  have hL (j : Fin 2) : 0 < independentOpticalLength u j :=
    opticalLength_pos _ _ (hU j) continuous_const (fun y => hu j y) (fun _ => zero_lt_one)
  intro he
  unfold independentMarkedModulus at he
  have hh := mul_left_cancel₀ (div_pos (hL 1) (hL 0)).ne' he
  apply h
  exact Real.sqrt_inj (div_pos (hb 0 _) (hb 1 _)).le (div_pos (hb 0 _) (hb 1 _)).le |>.mp hh

end PeriodicAcoustic.Class70
