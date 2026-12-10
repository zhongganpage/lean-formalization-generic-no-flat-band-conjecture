import PeriodicAcoustic.Class37AxialSliceFactor

/-! Complex conjugation gives the negative exterior bound on every
individual physical circle slice. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class37

open Class43

attribute [local instance] circleHaarMeasureSpace

/-- A positive-mode inequality for the conjugate finite family gives
the reversed inequality on the original negative modes. -/
theorem axialSlice_finiteMode_anticommutator_lower_negative_of_conj {ι : Type*}
    (S : Finset ι) (n : ι → ℤ) (g : ι → ℂ) (α : Cell → ℝ) (y : TransverseCell) (B : ℝ)
    (h : let U (t : UnitAddCircle) := ∑ i ∈ S, conj (g i)*fourier (-(n i)) t
      let DU (t : UnitAddCircle) := ∑ i ∈ S, (axialLabelMomentum (-(n i)) : ℂ)*
        (conj (g i)*fourier (-(n i)) t)
      B*(∫ t, ‖U t‖^2) ≤ ∫ t, 2*α (axialCirclePoint t y)*(conj (U t)*DU t).re) :
    let U (t : UnitAddCircle) := ∑ i ∈ S, g i*fourier (n i) t
    let DU (t : UnitAddCircle) := ∑ i ∈ S, (axialLabelMomentum (n i) : ℂ)*(g i*fourier (n i) t)
    B*(∫ t, ‖U t‖^2) ≤
      -(∫ t, 2*α (axialCirclePoint t y)*(conj (U t)*DU t).re) := by
  let U (t : UnitAddCircle) := ∑ i ∈ S, g i*fourier (n i) t
  let DU (t : UnitAddCircle) := ∑ i ∈ S, (axialLabelMomentum (n i) : ℂ)*(g i*fourier (n i) t)
  have hU (t : UnitAddCircle) : (∑ i ∈ S, conj (g i)*fourier (-(n i)) t) = conj (U t) := by
    simp only [U,map_sum,map_mul,fourier_neg]
  have hDU (t : UnitAddCircle) :
      (∑ i ∈ S, (axialLabelMomentum (-(n i)) : ℂ)*(conj (g i)*fourier (-(n i)) t)) = -conj (DU t) := by
    simp only [DU,map_sum,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [axialLabelMomentum,Int.cast_neg,Complex.ofReal_mul,Complex.ofReal_neg,
      Complex.conj_ofReal,map_mul,fourier_neg]
    ring
  have hFlux (t : UnitAddCircle) : (conj (conj (U t))*(-conj (DU t))).re = -(conj (U t)*DU t).re := by
    rw [Complex.conj_conj,mul_neg,Complex.neg_re]
    have he : U t*conj (DU t) = conj (conj (U t)*DU t) := by rw [map_mul,Complex.conj_conj]
    rw [he,Complex.conj_re]
  dsimp only at h
  simp_rw [hU,hDU,Complex.norm_conj,hFlux,mul_neg,integral_neg] at h
  exact h

/-- Negative exterior modes have the reversed sharp signed lower bound. -/
theorem axialSlice_finiteMode_anticommutator_lower_negative {ι : Type*} (S : Finset ι) (n : ι → ℤ) (g : ι → ℂ)
    {α : Cell → ℝ} (hα : Continuous α) {a : ℝ} (ha : 0 < a) (hfloor : ∀ x, a ≤ α x)
    {M N : ℕ} (hdegree : AxialProfileDegree M α) (hMN : M ≤ 2*(N+1)) (y : TransverseCell)
    (hn : ∀ i ∈ S, n i < -(N : ℤ)) :
    let U (t : UnitAddCircle) := ∑ i ∈ S, g i*fourier (n i) t
    let DU (t : UnitAddCircle) := ∑ i ∈ S, (axialLabelMomentum (n i) : ℂ)*(g i*fourier (n i) t)
    2*Real.pi*(2*((N : ℝ)+1)-M)*a*(∫ t, ‖U t‖^2) ≤
      -(∫ t, 2*α (axialCirclePoint t y)*(conj (U t)*DU t).re) :=
  axialSlice_finiteMode_anticommutator_lower_negative_of_conj S n g α y _
    (axialSlice_finiteMode_anticommutator_lower S (fun i => -(n i)) (fun i => conj (g i))
      hα ha hfloor hdegree hMN y (fun i hi => by have := hn i hi; omega))

end PeriodicAcoustic.Class37
