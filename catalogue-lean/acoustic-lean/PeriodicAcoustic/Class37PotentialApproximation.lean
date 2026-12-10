import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Uniform approximation of a continuous real periodic potential by real
trigonometric polynomials, with an explicit finite set of possible nonzero
Fourier frequencies. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class37

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : Type*} [Fintype d]

private theorem integral_character_pair_eq_zero {j n : d → ℤ} (h : j ≠ n) :
    (∫ x : UnitAddTorus d, mFourier (-j) x * mFourier n x) = 0 := by
  have hn := (orthonormal_iff_ite.mp (orthonormal_mFourier (d := d))) j n
  simpa only [ContinuousMap.inner_toLp, mFourierLp, ← mFourier_neg, ite_eq_right h, mul_comm] using hn

private theorem real_fourierPolynomial_coefficient_zero
    (T : C(UnitAddTorus d,ℂ)) (S : Finset (d → ℤ)) (a : (d → ℤ) → ℂ)
    (hT : ∀ x, T x = ∑ n ∈ S, a n * mFourier n x) {j : d → ℤ}
    (hj : ∀ n ∈ S, j ≠ n ∧ j ≠ -n) :
    mFourierCoeff (fun x => ((T x).re : ℂ)) j = 0 := by
  let f (n : d → ℤ) (x : UnitAddTorus d) := a n * (mFourier (-j) x * mFourier n x)
  let g (n : d → ℤ) (x : UnitAddTorus d) := conj (a n) * (mFourier (-j) x * mFourier (-n) x)
  have hf (n : d → ℤ) : Integrable (f n) := by
    have hc : Continuous (f n) := continuous_const.mul ((mFourier (-j)).continuous.mul (mFourier n).continuous)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg (n : d → ℤ) : Integrable (g n) := by
    have hc : Continuous (g n) := continuous_const.mul ((mFourier (-j)).continuous.mul (mFourier (-n)).continuous)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have heq (x : UnitAddTorus d) : mFourier (-j) x • ((T x).re : ℂ) =
      ∑ n ∈ S, (f n x + g n x)/2 := by
    have hre : ((T x).re : ℂ) = (T x + conj (T x))/2 := by
      rw [Complex.add_conj]
      push_cast
      ring
    rw [smul_eq_mul, hre, hT x, map_sum, ← Finset.sum_add_distrib, ← Finset.sum_div,
      ← mul_div_assoc, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    rw [map_mul, ← mFourier_neg]
    dsimp only [f,g]
    ring
  rw [mFourierCoeff, show (fun x => mFourier (-j) x • ((T x).re : ℂ)) = _ from funext heq,
    integral_finsetSum S (f := fun n x => (f n x + g n x)/2)
      (fun n _ => ((hf n).add (hg n)).div_const _)]
  apply Finset.sum_eq_zero
  intro n hn
  rw [integral_div, integral_add (hf n) (hg n)]
  simp only [f, g, integral_const_mul, integral_character_pair_eq_zero (hj n hn).1,
    integral_character_pair_eq_zero (hj n hn).2, mul_zero, add_zero, zero_div]

/-- For any tolerance, one can approximate a real continuous potential
uniformly by a real continuous potential with only finitely many possible
nonzero Fourier coefficients. The zero frequency may remain present. -/
theorem exists_real_trigonometric_approximation (V : UnitAddTorus d → ℝ) (hV : Continuous V)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (V₀ : UnitAddTorus d → ℝ) (J : Finset (d → ℤ)), Continuous V₀ ∧
      (∀ x, |V x - V₀ x| < δ) ∧ 0 ∉ J ∧
      ∀ j, j ≠ 0 → j ∉ J → mFourierCoeff (fun x => (V₀ x : ℂ)) j = 0 := by
  classical
  let U : C(UnitAddTorus d,ℂ) := ⟨fun x => (V x : ℂ), Complex.continuous_ofReal.comp hV⟩
  have hU : U ∈ closure (Submodule.span ℂ (range (mFourier (d := d))) : Set C(UnitAddTorus d,ℂ)) := by
    change U ∈ (Submodule.span ℂ (range (mFourier (d := d)))).topologicalClosure
    rw [span_mFourier_closure_eq_top]
    exact Submodule.mem_top
  obtain ⟨T,hT,hdist⟩ := Metric.mem_closure_iff.mp hU δ hδ
  obtain ⟨a,ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hT
  let S := a.support
  let J := (S ∪ S.image Neg.neg).erase 0
  have hsum (x : UnitAddTorus d) : T x = ∑ n ∈ S, a n * mFourier n x := by
    rw [← ha, Finsupp.sum, ContinuousMap.sum_apply]
    simp only [ContinuousMap.smul_apply, smul_eq_mul, S]
  refine ⟨fun x => (T x).re,J,Complex.continuous_re.comp T.continuous, ?_,
    Finset.notMem_erase 0 _, ?_⟩
  · intro x
    rw [dist_eq_norm] at hdist
    have hx : ‖U x - T x‖ ≤ ‖U - T‖ := (U-T).norm_coe_le_norm x
    change |(U x).re - (T x).re| < δ
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans_lt (hx.trans_lt hdist)
  · intro j hj0 hjJ
    apply real_fourierPolynomial_coefficient_zero T S a hsum
    intro n hn
    constructor
    · rintro rfl
      exact hjJ (Finset.mem_erase.mpr ⟨hj0, Finset.mem_union_left _ hn⟩)
    · rintro rfl
      exact hjJ (Finset.mem_erase.mpr ⟨hj0, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hn)⟩)

end PeriodicAcoustic.Class37
