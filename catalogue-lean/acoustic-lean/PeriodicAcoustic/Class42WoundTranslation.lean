import PeriodicAcoustic.Class42AxialResolventDifference
import PeriodicAcoustic.SmoothPeriodicScalar
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue

/-! Axial torus translations commute with the covariant derivative.
The additional real-phase scalar makes their infinitesimal generator
the shifted axial momentum. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ComplexConjugate InnerProductSpace Topology

namespace PeriodicAcoustic.Class42

attribute [local instance] circleHaarMeasureSpace
local instance : (volume : Measure UnitAddCircle).IsAddHaarMeasure :=
  inferInstanceAs AddCircle.haarAddCircle.IsAddHaarMeasure

/-- Physical torus translation by an arbitrary cell vector. -/
def cellTranslation (y : Cell) : CellL2 →ₗᵢ[ℂ] CellL2 :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x => x+y) (measurePreserving_add_right volume y)

theorem cellTranslation_ae (y : Cell) (f : CellL2) :
    ∀ᵐ x ∂(volume : Measure Cell), cellTranslation y f x = f (x+y) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume y)

theorem cellTranslation_coeff (y : Cell) (f : CellL2) (n : Index) :
    mFourierCoeff (cellTranslation y f) n = mFourier (-n) (-y)*mFourierCoeff f n := by
  unfold mFourierCoeff
  rw [← integral_const_mul]
  simp only [smul_eq_mul]
  rw [← integral_add_right_eq_self
    (fun x : Cell => mFourier (-n) (-y) * (mFourier (-n) x * f x)) y]
  apply integral_congr_ae
  filter_upwards [cellTranslation_ae y f] with x hx
  rw [hx,← mul_assoc,mul_comm (mFourier (-n) (-y)),← mFourier_eval_add]
  simp

/-- The natural action of torus translation on a real weak fibre. -/
def cellTranslateForm (y : Cell) {k : Phase} (u : FormVector k) : FormVector k where
  val := cellTranslation y u.val
  grad j := cellTranslation y (u.grad j)
  grad_coeff j n := by simp only [cellTranslation_coeff,u.grad_coeff,mul_left_comm]

/-- Translating the field and both test functions preserves the weak pairing. -/
theorem weakForm_cellTranslate (A : Field) (y : Cell) {k : Phase} (v u : FormVector k) :
    weakForm (fun x => A (x+y)) (cellTranslateForm y v) (cellTranslateForm y u) =
      weakForm A v u := by
  unfold weakForm
  rw [← integral_add_right_eq_self
    (fun x => pairing A x (fun i => v.grad i x) (fun j => u.grad j x)) y]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (fun i => cellTranslation_ae y (v.grad i)),
    ae_all_iff.mpr (fun i => cellTranslation_ae y (u.grad i))] with x hv hu
  exact congrArg₂ (pairing (fun x => A (x+y)) x) (funext hv) (funext hu)

theorem cellTranslation_neg_apply (y : Cell) (f : CellL2) :
    cellTranslation y (cellTranslation (-y) f) = f := by
  apply Lp.ext
  filter_upwards [cellTranslation_ae y (cellTranslation (-y) f),
    (measurePreserving_add_right volume y).quasiMeasurePreserving.ae
      (cellTranslation_ae (-y) f)] with x h₁ h₂
  rw [h₁,h₂]
  simp

theorem cellTranslateForm_neg_apply (y : Cell) {k : Phase} (u : FormVector k) :
    cellTranslateForm y (cellTranslateForm (-y) u) = u := by
  cases u
  simp only [cellTranslateForm,cellTranslation_neg_apply]

/-- Axial translation with the scalar Bloch phase included. -/
def axialShift (k : Phase) (t : ℝ) : CellL2 →ₗ[ℂ] CellL2 :=
  Complex.exp ((k 0 : ℂ)*Complex.I*t) • (cellTranslation (coordinateShift 0 t)).toLinearMap

private theorem coordinateShift_neg (j : Fin 3) (t : ℝ) :
    -coordinateShift j t = coordinateShift j (-t) := by
  funext i
  by_cases h : i = j <;> simp [coordinateShift,h]

theorem axialShift_coeff (k : Phase) (t : ℝ) (f : CellL2) (n : Index) :
    mFourierCoeff (axialShift k t f) n =
      Complex.exp ((momentum k n 0 : ℂ)*Complex.I*t) * mFourierCoeff f n := by
  rw [← coefficientCLM_apply,axialShift]
  simp only [LinearMap.smul_apply,LinearIsometry.coe_toLinearMap,map_smul,
    coefficientCLM_apply,smul_eq_mul,cellTranslation_coeff,coordinateShift_neg,mFourier_coordinateShift]
  rw [← mul_assoc,← Complex.exp_add]
  congr 2
  simp only [momentum,Pi.neg_apply,Int.cast_neg]
  push_cast
  ring

private theorem exp_momentum_hasDerivAt (a t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp ((a : ℂ)*Complex.I*s))
      ((a : ℂ)*Complex.I*Complex.exp ((a : ℂ)*Complex.I*t)) t := by
  have hbase : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
    simpa only [id_eq,Complex.ofReal_one] using (hasDerivAt_id t).ofReal_comp
  simpa only [mul_one,mul_comm] using
    (hbase.const_mul ((a : ℂ)*Complex.I)).cexp

private theorem exp_momentum_norm (a t : ℝ) : ‖Complex.exp ((a : ℂ)*Complex.I*t)‖ = 1 := by
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

private theorem exp_momentum_increment_le (a t : ℝ) :
    ‖Complex.exp ((a : ℂ)*Complex.I*t) - 1‖ ≤ |a| * |t| := by
  have h (s : ℝ) : ‖(a : ℂ)*Complex.I*Complex.exp ((a : ℂ)*Complex.I*s)‖ ≤ |a| := by
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,exp_momentum_norm,mul_one,le_refl]
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := fun s : ℝ => Complex.exp ((a : ℂ)*Complex.I*s))
    (f' := fun s : ℝ => (a : ℂ)*Complex.I*Complex.exp ((a : ℂ)*Complex.I*s))
    (s := univ) (x := 0) (y := t) (C := |a|)
    (fun s _ => (exp_momentum_hasDerivAt a s).hasDerivWithinAt)
    (fun s _ => h s)
    (convex_univ) (mem_univ _) (mem_univ _)
  simpa only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,sub_zero,Real.norm_eq_abs] using hm

/-- The real-phase increment of an axial translation is bounded by the
axial covariant gradient. The bound is uniform over all real phases. -/
theorem axialShift_sub_le (k : Phase) (t : ℝ) (u : FormVector k) :
    ‖axialShift k t u.val-u.val‖ ≤ |t| * ‖u.grad 0‖ := by
  let w := axialShift k t u.val-u.val
  have hn (n : Index) : ‖mFourierCoeff w n‖^2 ≤
      |t| ^ 2 * ‖mFourierCoeff (u.grad 0) n‖^2 := by
    simp only [w,← coefficientCLM_apply,map_sub]
    rw [coefficientCLM_apply,coefficientCLM_apply,coefficientCLM_apply,axialShift_coeff,u.grad_coeff,
      ← sub_one_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,mul_pow]
    calc
      _ ≤ (|momentum k n 0| * |t|)^2*‖mFourierCoeff u.val n‖^2 := by
        gcongr
        exact exp_momentum_increment_le _ _
      _ = _ := by ring
  have hsq : ‖w‖^2 ≤ (|t| * ‖u.grad 0‖)^2 := by
    rw [← mass_eq_norm w,mul_pow,← mass_eq_norm (u.grad 0)]
    unfold mass
    rw [← tsum_mul_left]
    exact (hasSum_sq_mFourierCoeff w).summable.tsum_le_tsum hn
      ((hasSum_sq_mFourierCoeff (u.grad 0)).summable.mul_left _)
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

theorem axialDifferenceCoeff_tendsto (k : Phase) (f : CellL2) (n : Index) :
    Tendsto (fun t : ℝ => mFourierCoeff (((t⁻¹ : ℝ) : ℂ) • (axialShift k t f-f)) n)
      (𝓝[≠] 0) (𝓝 (((momentum k n 0 : ℂ)*Complex.I)*mFourierCoeff f n)) := by
  let p := momentum k n 0
  have h := ((exp_momentum_hasDerivAt p 0).mul_const (mFourierCoeff f n)).tendsto_slope_zero
  simp_rw [← coefficientCLM_apply]
  simp only [map_smul,map_sub,coefficientCLM_apply,axialShift_coeff,smul_eq_mul]
  simpa only [zero_add,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one,one_mul,
    Complex.real_smul,p] using h

private def scaleForm {k : Phase} (c : ℂ) (u : FormVector k) : FormVector k where
  val := c • u.val
  grad i := c • u.grad i
  grad_coeff i n := by
    simp_rw [← coefficientCLM_apply]
    simp only [map_smul,smul_eq_mul,coefficientCLM_apply,u.grad_coeff,mul_left_comm]

/-- The axial translation of the complete shifted weak graph. -/
def axialTranslateForm {k : Phase} (t : ℝ) (u : FormVector k) : FormVector k :=
  scaleForm (Complex.exp ((k 0 : ℂ)*Complex.I*t)) (cellTranslateForm (coordinateShift 0 t) u)

@[simp] theorem axialTranslateForm_val {k : Phase} (t : ℝ) (u : FormVector k) :
    (axialTranslateForm t u).val = axialShift k t u.val := rfl

@[simp] theorem axialTranslateForm_grad {k : Phase} (t : ℝ) (u : FormVector k) (i : Fin 3) :
    (axialTranslateForm t u).grad i = axialShift k t (u.grad i) := rfl

theorem axialShift_norm (k : Phase) (t : ℝ) (f : CellL2) :
    ‖axialShift k t f‖ = ‖f‖ := by
  change ‖Complex.exp ((k 0 : ℂ)*Complex.I*t) • cellTranslation (coordinateShift 0 t) f‖ = _
  rw [norm_smul,exp_momentum_norm,LinearIsometry.norm_map,one_mul]

theorem axialShift_neg_adjoint (k : Phase) (t : ℝ) (v f : CellL2) :
    inner ℂ v (axialShift k t f) = inner ℂ (axialShift k (-t) v) f := by
  change inner ℂ v (Complex.exp ((k 0 : ℂ)*Complex.I*t) • cellTranslation (coordinateShift 0 t) f) =
    inner ℂ (Complex.exp ((k 0 : ℂ)*Complex.I*(((-t : ℝ) : ℂ))) •
      cellTranslation (coordinateShift 0 (-t)) v) f
  rw [inner_smul_right,inner_smul_left,← coordinateShift_neg]
  have hinner := (cellTranslation (coordinateShift 0 t)).inner_map_map
    (cellTranslation (-coordinateShift 0 t) v) f
  rw [cellTranslation_neg_apply] at hinner
  rw [hinner]
  congr 1
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul,map_neg,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg]
  ring

private theorem weakForm_scale_right (A : Field) (hA : BoundedField A) {k : Phase}
    (v u : FormVector k) (c : ℂ) : weakForm A v (scaleForm c u) = c * weakForm A v u := by
  rw [weakForm_eq_fieldEntryCLM A hA,weakForm_eq_fieldEntryCLM A hA]
  simp [scaleForm,map_smul,inner_smul_right,Finset.mul_sum]

theorem weakShift_axialTranslate (A : Field) (t : ℝ)
    (hB : BoundedField (fun x => A (x + coordinateShift 0 t))) {k : Phase}
    (f : CellL2) (u : FormVector k)
    (hu : ∀ v : FormVector k, weakForm A v u + inner ℂ v.val u.val = inner ℂ v.val f) :
    ∀ v : FormVector k,
      weakForm (fun x => A (x + coordinateShift 0 t)) v (axialTranslateForm t u) +
        inner ℂ v.val (axialTranslateForm t u).val = inner ℂ v.val (axialShift k t f) := by
  intro v
  let y := coordinateShift 0 t
  let c := Complex.exp ((k 0 : ℂ)*Complex.I*t)
  obtain ⟨w, rfl⟩ : ∃ w : FormVector k, cellTranslateForm y w = v :=
    ⟨cellTranslateForm (-y) v, cellTranslateForm_neg_apply y v⟩
  change weakForm (fun x => A (x+y)) (cellTranslateForm y w)
      (scaleForm c (cellTranslateForm y u)) +
    inner ℂ (cellTranslation y w.val) (c • cellTranslation y u.val) =
      inner ℂ (cellTranslation y w.val) (c • cellTranslation y f)
  rw [weakForm_scale_right _ hB,weakForm_cellTranslate A y]
  simp only [inner_smul_right,LinearIsometry.inner_map_map,← mul_add,hu]

end PeriodicAcoustic.Class42
