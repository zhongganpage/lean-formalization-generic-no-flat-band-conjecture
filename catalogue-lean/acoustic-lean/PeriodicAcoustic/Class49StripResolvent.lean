import PeriodicAcoustic.Class49AnalyticPanels
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! On every detuned vertical layer the actual unbounded horizontal
diagonal has a bounded inverse on ℓ²(ℤ). These are the horizontal inverse
bounds needed in the vertical signed-form estimate of Class 65. -/

noncomputable section
open scoped ENNReal
namespace PeriodicAcoustic.Class49.AnalyticStrip

abbrev Horizontal := lp (fun _ : ℤ => ℂ) 2

def horizontalSymbol (β e : ℝ) (r m : ℤ) : ℝ := ((m:ℝ)+β)^2+(r:ℝ)^2-e

def layerGap (K Dplus Dminus : ℝ) (r : ℤ) := min (Dplus+(r:ℝ)^2) (K^2+Dminus-(r:ℝ)^2)

def RowEquation (β e : ℝ) (r : ℤ) (u f : Horizontal) : Prop :=
  ∀ m, (horizontalSymbol β e r m : ℂ)*u m = f m

/-- A solution of a horizontal row equation satisfies the diagonal
resolvent estimate with the certified layer-dependent lower bound. -/
theorem Detuned.row_bound {β e K Dplus Dminus : ℝ} (h : Detuned β e K Dplus Dminus)
    (r : ℤ) (hr : |(r:ℝ)| ≤ K) (u f : Horizontal) (hf : RowEquation β e r u f) :
    layerGap K Dplus Dminus r * ‖u‖ ≤ ‖f‖ := by
  let b := layerGap K Dplus Dminus r
  have hb : 0 < b := (h 0 r hr).1
  have hh (m : ℤ) : b ≤ |horizontalSymbol β e r m| := (h m r hr).2.le
  have pt (m : ℤ) : ‖((b:ℂ) • u : Horizontal) m‖ ≤ ‖f m‖ := by
    rw [← hf m,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,norm_mul,norm_mul,
      Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hb]
    exact mul_le_mul_of_nonneg_right (hh m) (norm_nonneg _)
  have hz := lp.norm_mono (by norm_num : (2:ℝ≥0∞) ≠ 0) pt
  simpa only [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb] using hz

/-- For each horizontal forcing the diagonal equation has a unique ℓ²
solution. Its weighted norm is bounded by the forcing norm. -/
theorem Detuned.row_resolvent {β e K Dplus Dminus : ℝ} (h : Detuned β e K Dplus Dminus)
    (r : ℤ) (hr : |(r:ℝ)| ≤ K) (f : Horizontal) :
    ∃! u : Horizontal, RowEquation β e r u f ∧ layerGap K Dplus Dminus r * ‖u‖ ≤ ‖f‖ := by
  let b := layerGap K Dplus Dminus r
  have hb : 0 < b := (h 0 r hr).1
  have hsym (m : ℤ) : b < |horizontalSymbol β e r m| := (h m r hr).2
  have hn (m : ℤ) : (horizontalSymbol β e r m : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (abs_pos.mp (hb.trans (hsym m)))
  let v (m : ℤ) := f m / (horizontalSymbol β e r m : ℂ)
  have hp (m : ℤ) : ‖v m‖ ≤ ‖(((b⁻¹:ℝ):ℂ) • f : Horizontal) m‖ := by
    simp only [v,norm_div,Complex.norm_real,Real.norm_eq_abs,lp.coeFn_smul,Pi.smul_apply,
      norm_smul,abs_of_pos (inv_pos.mpr hb)]
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using one_div_le_one_div_of_le hb (hsym m).le)
      (norm_nonneg _)
  let u : Horizontal := ⟨v,(lp.memℓp (((b⁻¹:ℝ):ℂ) • f : Horizontal)).mono' hp⟩
  have he : RowEquation β e r u f := by
    intro m
    change (horizontalSymbol β e r m : ℂ)*(f m/(horizontalSymbol β e r m : ℂ)) = _
    field_simp [hn m]
  refine ⟨u,⟨he,h.row_bound r hr u f he⟩,?_⟩
  rintro z ⟨hz,_⟩
  apply lp.ext
  exact funext fun m => mul_left_cancel₀ (hn m) ((hz m).trans (he m).symm)

theorem archived_row_resolvent (p : Panel) (hp : p ∈ analyticPanels) (e : ℝ)
    (hl : (p.lower:ℝ)/100 ≤ e) (hu : e ≤ (p.upper:ℝ)/100)
    (r : ℤ) (hr : |(r:ℝ)| ≤ 11) (f : Horizontal) :
    ∃! u : Horizontal, RowEquation (phase p.label) e r u f ∧
      layerGap 11 15 12 r * ‖u‖ ≤ ‖f‖ :=
  (archived_detuning p hp e hl hu).row_resolvent r hr f

end PeriodicAcoustic.Class49.AnalyticStrip
