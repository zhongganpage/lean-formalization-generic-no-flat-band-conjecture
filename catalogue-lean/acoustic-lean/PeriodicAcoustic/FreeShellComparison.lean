import PeriodicAcoustic.InertiaBracket
import PeriodicAcoustic.ComplexFourierBandwidth

/-! A comparison with two consecutive free shells, directly for the
physical weak fibre. The low free modes serve as the negative trials
and their coefficients as the observations. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- The pointwise upper coefficient bound controls the whole kinetic form. -/
theorem weakForm_ceiling {A : Field} {b : ℝ} (hA : BoundedField A)
    (hupper : ∀ x (v : Phase),
      (∑ i, ∑ j, A x i j * (v i * v j)) ≤ b * ∑ i, v i^2)
    {k : Phase} (u : FormVector k) :
    (weakForm A u u).re ≤ b * kinetic k (mFourierCoeff u.val) := by
  have hnegA : BoundedField (-A) := by
    obtain ⟨C,hC⟩ := hA.bound
    exact ⟨fun i j => (hA.measurable i j).neg, ⟨C,fun i j => (hC i j).mono
      fun x hx => by simpa only [Pi.neg_apply, abs_neg] using hx⟩⟩
  have hneg : RealElliptic (-A) (-b) := by
    intro x v
    simpa only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff]
      using neg_le_neg (hupper x v)
  have h := weakForm_floor hnegA hneg u
  have hform : weakForm (-A) u u = -weakForm A u u := by
    simp only [weakForm, pairing, Pi.neg_apply, Complex.ofReal_neg, neg_mul,
      Finset.sum_neg_distrib, integral_neg]
  rw [hform, Complex.neg_re, neg_mul, neg_le_neg_iff] at h
  exact h

theorem kinetic_le_of_fourier_support (k : Phase) (u : FormVector k)
    (S : Finset Index) {v : ℝ} (hS : ∀ n ∈ S, modeWeight k n ≤ v)
    (hu : ∀ n ∉ S, mFourierCoeff u.val n = 0) :
    kinetic k (mFourierCoeff u.val) ≤ v * ‖u.val‖^2 := by
  rw [← mass_eq_norm, kinetic, mass, ← tsum_mul_left]
  exact (gradient_parseval k u.val u.grad u.grad_coeff).summable.tsum_le_tsum
    (fun n => by
      by_cases hn : n ∈ S
      · exact mul_le_mul_of_nonneg_right (hS n hn) (sq_nonneg _)
      · simp [hu n hn])
    ((hasSum_sq_mFourierCoeff u.val).summable.mul_left v)

theorem kinetic_ge_of_fourier_exterior (k : Phase) (u : FormVector k)
    (S : Finset Index) {w : ℝ} (hS : ∀ n ∉ S, w ≤ modeWeight k n)
    (hu : ∀ n ∈ S, mFourierCoeff u.val n = 0) :
    w * ‖u.val‖^2 ≤ kinetic k (mFourierCoeff u.val) := by
  have h := exterior_mass_bound k S _ w hS (hasSum_sq_mFourierCoeff u.val).summable
    (gradient_parseval k u.val u.grad u.grad_coeff).summable
  have hz : (∑ n ∈ S, ‖mFourierCoeff u.val n‖^2) = 0 :=
    Finset.sum_eq_zero fun n hn => by simp only [hu n hn, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  simpa only [mass_eq_norm, hz, sub_zero] using h

/-- If the retained free weights are at most `v` and all exterior weights
are at least `w`, the open comparison interval `(b*v, a*w)` is absent
at that same phase. This proof uses the physical Fourier mass on both spaces. -/
theorem omitted_between_free_shells (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i j, A x i j = A x j i) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hell : RealElliptic A a) (hupper : ∀ x (z : Phase),
      (∑ i, ∑ j, A x i j * (z i * z j)) ≤ b * ∑ i, z i^2)
    (k : Phase) (S : Finset Index) (v w : ℝ)
    (hupperModes : ∀ n ∈ S, modeWeight k n ≤ v)
    (hlowerModes : ∀ n ∉ S, w ≤ modeWeight k n)
    {E : ℝ} (hEl : b*v < E) (hEr : E < a*w) :
    ¬ Present A k E := by
  let J : lowGraph 0 S →ₗ[ℂ] formGraph 0 := (lowGraph 0 S).subtype
  let O : formGraph 0 →ₗ[ℂ] lowGraph 0 S :=
    (lowGraphCoordinateEquiv 0 S).symm.toLinearEquiv.toLinearMap.comp
      (graphCoefficients 0 S).toLinearMap
  have inner_pencil (u : formGraph 0) :
      (inner ℂ u (formPencil A hA E k u)).re =
        (weakForm A (fibreChart k u) (fibreChart k u)).re - E * ‖(fibreChart k u).val‖^2 := by
    rw [inner_formPencil_physical, ← chart_apply, ← chart_value k u]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [← RCLike.re_eq_complex_re, ← norm_sq_eq_re_inner]
  refine Inertia.omitted_of_comparisons A hA hsym k E E J O ?_ ?_ E ⟨le_rfl,le_rfl⟩
  · intro u hu
    let f := fibreChart k (J u)
    have hf : f.val ≠ 0 := by
      intro h
      apply hu
      apply Subtype.ext
      apply formGraph_zero_of_value_zero 0 (J u)
      simpa only [f,chart_value] using h
    have hs (n : Index) (hn : n ∉ S) : mFourierCoeff f.val n = 0 := by
      rw [show f.val = formGraphValue 0 u.1 from chart_value k (J u)]
      exact (fourierGraphSupported_iff_mem_lowGraph S u.1).mpr u.property n hn
    have h := (weakForm_ceiling hA hupper f).trans
      (mul_le_mul_of_nonneg_left (kinetic_le_of_fourier_support k f S hupperModes hs) hb)
    rw [inner_pencil]
    change (weakForm A f f).re - E * ‖f.val‖^2 < 0
    have hlt := mul_lt_mul_of_pos_right hEl (sq_pos_of_pos (norm_pos_iff.mpr hf))
    nlinarith only [h, hlt]
  · intro u hu hO
    let f := fibreChart k u
    have hf : f.val ≠ 0 := fun h => hu (formGraph_zero_of_value_zero 0 u (by
      simpa only [f,chart_value] using h))
    have hzero : graphCoefficients 0 S u = 0 := by
      apply (lowGraphCoordinateEquiv 0 S).symm.injective
      rw [map_zero]
      exact hO
    have hs (n : Index) (hn : n ∈ S) : mFourierCoeff f.val n = 0 := by
      rw [show f.val = formGraphValue 0 u from chart_value k u]
      exact (mem_exteriorGraph 0 S u).mp
        ((mem_exteriorGraph_iff_graphCoefficients_zero 0 S u).mpr hzero) n hn
    have h := (mul_le_mul_of_nonneg_left (kinetic_ge_of_fourier_exterior k f S hlowerModes hs) ha).trans
      (weakForm_floor hA hell f)
    rw [inner_pencil]
    change 0 < (weakForm A f f).re - E * ‖f.val‖^2
    have hlt := mul_lt_mul_of_pos_right hEr (sq_pos_of_pos (norm_pos_iff.mpr hf))
    nlinarith only [h, hlt]

end PeriodicAcoustic
