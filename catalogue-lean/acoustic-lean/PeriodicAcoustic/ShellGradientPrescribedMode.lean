import PeriodicAcoustic.ShellGradientProduct

/-! A single strictly exposed mode suffices for Fourier uncancellation.
The other support can have several maximizers of the same height. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- A nonzero function with finite Fourier support has a nonzero
coefficient on the specified support. -/
theorem exists_mem_fourier_support_coeff_ne_zero {f : CellL2} (hf : f ≠ 0)
    (S : Finset Index) (hS : ∀ n ∉ S, mFourierCoeff f n = 0) :
    ∃ n ∈ S, mFourierCoeff f n ≠ 0 := by
  classical
  by_contra! h
  apply hf
  apply mFourierBasis.repr.injective
  rw [map_zero]
  apply lp.ext
  funext n
  rw [mFourierBasis_repr,lp.coeFn_zero,Pi.zero_apply]
  by_cases hn : n ∈ S
  · exact h n hn
  · exact hS n hn

/-- Pairing any maximal-height mode on the left with a strictly exposed
mode on the right yields a sum attained by just that pair. -/
theorem exists_unique_pair_sum_exposed_right (S T : Finset Index) (hS : S.Nonempty)
    {m : Index} (height : Index →+ ℤ)
    (hm : ∀ j ∈ T, j ≠ m → height j < height m) :
    ∃ n ∈ S, ∀ i ∈ S, ∀ j ∈ T, i+j = n+m → i = n ∧ j = m := by
  obtain ⟨n,hn,hmax⟩ := S.exists_max_image height hS
  refine ⟨n,hn,fun i hi j hj he => ?_⟩
  have hjm : j = m := by
    by_contra hne
    have hh := congrArg height he
    simp only [map_add] at hh
    have hlt := hm j hj hne
    have hi' := hmax i hi
    omega
  subst j
  exact ⟨add_right_cancel he,rfl⟩

/-- A prescribed nonzero Fourier mode with a strictly exposing height
only needs nonzero momentum dots with modes on the other side. -/
theorem shiftedGradient_dot_not_ae_zero_of_exposed_right {k l : Phase}
    (u : FormVector k) (v : FormVector l) (hu : u.val ≠ 0)
    (S T : Finset Index)
    (hS : ∀ n ∉ S, mFourierCoeff u.val n = 0)
    (hT : ∀ j ∉ T, mFourierCoeff v.val j = 0)
    {m : Index} (hm : m ∈ T) (hvm : mFourierCoeff v.val m ≠ 0)
    (height : Index →+ ℤ)
    (hexposed : ∀ j ∈ T, j ≠ m → height j < height m)
    (hdot : ∀ n ∈ S, (∑ i, momentum k n i * momentum l m i) ≠ 0) :
    ¬ ∀ᵐ x ∂(volume : Measure Cell), ∑ i, u.grad i x * v.grad i x = 0 := by
  classical
  let S₀ := S.filter fun n => mFourierCoeff u.val n ≠ 0
  have hS₀ : S₀.Nonempty := by
    obtain ⟨n,hn,hnc⟩ := exists_mem_fourier_support_coeff_ne_zero hu S hS
    exact ⟨n,Finset.mem_filter.mpr ⟨hn,hnc⟩⟩
  have h₀ (n : Index) (hn : n ∉ S₀) : mFourierCoeff u.val n = 0 := by
    by_contra h
    exact hn (Finset.mem_filter.mpr ⟨by_contra fun hns => h (hS n hns),h⟩)
  obtain ⟨n,hn,hunique⟩ := exists_unique_pair_sum_exposed_right S₀ T hS₀ height hexposed
  intro hortho
  have hP : pairedFourierPolynomial S₀ T (shiftedGradientDotCoefficient u v) = 0 := by
    apply Lp.ext
    filter_upwards [shiftedGradientDot_pairedFourierPolynomial_ae u v S₀ T h₀ hT,hortho,
      Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure Cell))] with x hx ho hz
    exact hx.trans (ho.trans hz.symm)
  have hcoeff := pairedFourierPolynomial_coeff_unique S₀ T (shiftedGradientDotCoefficient u v)
    hn hm hunique
  rw [hP,← mFourierBasis_repr,map_zero,lp.coeFn_zero,Pi.zero_apply] at hcoeff
  obtain ⟨hns,hnc⟩ := Finset.mem_filter.mp hn
  exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (hdot n hns)) hnc) hvm hcoeff.symm

end PeriodicAcoustic
