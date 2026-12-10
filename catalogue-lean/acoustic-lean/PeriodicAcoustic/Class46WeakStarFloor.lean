import PeriodicAcoustic.SmoothScalarConductivity
import Mathlib.MeasureTheory.Measure.OpenPos

/-! A positive axial floor passes to a continuous weak-star limit. -/

noncomputable section

open Filter Function MeasureTheory Set UnitAddTorus
open scoped Topology

namespace PeriodicAcoustic.Class46

attribute [local instance] circleHaarMeasureSpace

/-- The common pointwise floor survives weak-star convergence. The test is
the positive part of the floor deficit of the continuous limit. -/
theorem axialFloor_of_weakStar {ι : Type*} (l : Filter ι) [l.NeBot]
    (α₀ : Cell → ℝ) (hα₀ : Continuous α₀)
    (α : ι → Cell → ℝ) (hα : ∀ i, Continuous (α i))
    {a : ℝ} (hFloor : ∀ i x, a ≤ α i x)
    (hWeak : ∀ φ : Cell → ℂ, Integrable φ volume →
      Tendsto (fun i => ∫ x : Cell, ((α i x-α₀ x : ℝ) : ℂ)*φ x) l (𝓝 0)) :
    ∀ x, a ≤ α₀ x := by
  let _ : (volume : Measure UnitAddCircle).IsAddHaarMeasure :=
    inferInstanceAs AddCircle.haarAddCircle.IsAddHaarMeasure
  let g (x : Cell) := max 0 (a-α₀ x)
  have hg : Continuous g := continuous_const.max (continuous_const.sub hα₀)
  have hg₀ (x : Cell) : 0 ≤ g x := le_max_left _ _
  let φ (x : Cell) := (g x : ℂ)
  have hφ : Continuous φ := Complex.continuous_ofReal.comp hg
  have hInt : Integrable φ (volume : Measure Cell) :=
    hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace φ)
  have ht := (Complex.continuous_re.tendsto 0).comp (hWeak φ hInt)
  have hProd (i : ι) : Integrable (fun x : Cell => (α i x-α₀ x)*g x) :=
    (((hα i).sub hα₀).mul hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hRe (i : ι) :
      (∫ x : Cell, ((α i x-α₀ x : ℝ) : ℂ)*φ x).re = ∫ x : Cell, (α i x-α₀ x)*g x := by
    have hi : Integrable (fun x : Cell => ((α i x-α₀ x : ℝ) : ℂ)*φ x) :=
      ((Complex.continuous_ofReal.comp ((hα i).sub hα₀)).mul hφ).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simpa only [RCLike.re_eq_complex_re,φ,← Complex.ofReal_mul,Complex.ofReal_re] using (integral_re hi).symm
  have hLim : Tendsto (fun i => ∫ x : Cell, (α i x-α₀ x)*g x) l (𝓝 0) := by
    simpa only [Function.comp_def,Complex.zero_re,hRe] using ht
  have hg₂ : Integrable (fun x => g x^2) (volume : Measure Cell) :=
    (hg.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hLower (i : ι) : (∫ x : Cell, g x^2) ≤ ∫ x : Cell, (α i x-α₀ x)*g x := by
    apply integral_mono hg₂ (hProd i)
    intro x
    change g x^2 ≤ (α i x-α₀ x)*g x
    by_cases h : a ≤ α₀ x
    · simp only [g,max_eq_left (sub_nonpos.mpr h),zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,le_refl]
    · rw [pow_two]
      apply mul_le_mul_of_nonneg_right _ (hg₀ x)
      rw [show g x = a-α₀ x from max_eq_right (sub_nonneg.mpr (le_of_not_ge h))]
      exact sub_le_sub_right (hFloor i x) _
  have hle : (∫ x : Cell, g x^2) ≤ 0 :=
    isClosed_Ici.mem_of_tendsto hLim (Eventually.of_forall hLower)
  have he : (∫ x : Cell, g x^2) = 0 := le_antisymm hle (integral_nonneg fun _ => sq_nonneg _)
  have hZero := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (g x)) hg₂).mp he
  have hZero' := ((hg.pow 2).ae_eq_iff_eq (μ := (volume : Measure Cell)) continuous_const).mp hZero
  intro x
  have hx : g x^2 = 0 := congrFun hZero' x
  have hgZero : g x = 0 := sq_eq_zero_iff.mp hx
  exact sub_nonpos.mp ((le_max_right 0 (a-α₀ x)).trans_eq hgZero)

end PeriodicAcoustic.Class46
