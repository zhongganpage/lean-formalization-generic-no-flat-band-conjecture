import PeriodicAcoustic.FreeShellComparison
import PeriodicAcoustic.InertiaEndpoint

/-! Endpoint versions of the free-shell comparison. An actual eigenvector
must attain the two relevant kinetic and material inequalities. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- At the upper comparison value of the retained modes, a strict gap
above it forces any kernel into the retained modes and saturates the
upper kinetic and coefficient bounds. At the lower exterior comparison
value, the dual statement holds when the retained modes stay negative. -/
theorem saturation_between_free_shells (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i j, A x i j = A x j i) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hell : RealElliptic A a) (hupper : ∀ x (z : Phase),
      (∑ i, ∑ j, A x i j * (z i*z j)) ≤ b * ∑ i, z i^2)
    (k : Phase) (S : Finset Index) (v w : ℝ)
    (hupperModes : ∀ n ∈ S, modeWeight k n ≤ v)
    (hlowerModes : ∀ n ∉ S, w ≤ modeWeight k n)
    {E : ℝ} (hEl : b*v ≤ E) (hEr : E ≤ a*w)
    (hp : Present A k E) :
    (E < a*w → ∃ u : FormVector k, u.val ≠ 0 ∧
      (∀ n ∉ S, mFourierCoeff u.val n = 0) ∧
      kinetic k (mFourierCoeff u.val) = v*‖u.val‖^2 ∧
      (weakForm A u u).re = b*kinetic k (mFourierCoeff u.val)) ∧
    (b*v < E → ∃ u : FormVector k, u.val ≠ 0 ∧
      (∀ n ∈ S, mFourierCoeff u.val n = 0) ∧
      kinetic k (mFourierCoeff u.val) = w*‖u.val‖^2 ∧
      (weakForm A u u).re = a*kinetic k (mFourierCoeff u.val)) := by
  let T := (formPencil A hA E k).toLinearMap
  let J : lowGraph 0 S →ₗ[ℂ] formGraph 0 := (lowGraph 0 S).subtype
  let O : formGraph 0 →ₗ[ℂ] lowGraph 0 S :=
    (lowGraphCoordinateEquiv 0 S).symm.toLinearEquiv.toLinearMap.comp
      (graphCoefficients 0 S).toLinearMap
  let ψ := fibreChart k
  have hsymT := Inertia.formPencil_symmetric A hA hsym E k
  have hmassNonzero (u : formGraph 0) (hu : u ≠ 0) : (ψ u).val ≠ 0 := fun hz =>
    hu (formGraph_zero_of_value_zero 0 u (by simpa only [ψ,chart_value] using hz))
  have hlowSupport (u : lowGraph 0 S) (n : Index) (hn : n ∉ S) :
      mFourierCoeff (ψ (J u)).val n = 0 := by
    rw [show (ψ (J u)).val = formGraphValue 0 u.1 from chart_value k (J u)]
    exact (fourierGraphSupported_iff_mem_lowGraph S u.1).mpr u.property n hn
  have htailSupport (u : formGraph 0) (h : O u = 0) (n : Index) (hn : n ∈ S) :
      mFourierCoeff (ψ u).val n = 0 := by
    have hzero : graphCoefficients 0 S u = 0 := by
      apply (lowGraphCoordinateEquiv 0 S).symm.injective
      rw [map_zero]
      exact h
    rw [show (ψ u).val = formGraphValue 0 u from chart_value k u]
    exact (mem_exteriorGraph 0 S u).mp
      ((mem_exteriorGraph_iff_graphCoefficients_zero 0 S u).mpr hzero) n hn
  have hform (u : formGraph 0) :
      (inner ℂ u (T u)).re = (weakForm A (ψ u) (ψ u)).re - E*‖(ψ u).val‖^2 := by
    change (inner ℂ u (formPencil A hA E k u)).re = _
    rw [inner_formPencil_physical, ← chart_apply, ← chart_value k u]
    simp only [ψ, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [← RCLike.re_eq_complex_re, ← norm_sq_eq_re_inner]
  have hlow (u : lowGraph 0 S) :
      (inner ℂ (J u) (T (J u))).re ≤ (b*v-E)*‖(ψ (J u)).val‖^2 := by
    rw [hform]
    have h := (weakForm_ceiling hA hupper (ψ (J u))).trans
      (mul_le_mul_of_nonneg_left (kinetic_le_of_fourier_support k _ S hupperModes
        (hlowSupport u)) hb.le)
    nlinarith only [h]
  have htail (u : formGraph 0) (h : O u = 0) :
      (a*w-E)*‖(ψ u).val‖^2 ≤ (inner ℂ u (T u)).re := by
    rw [hform]
    have h' := (mul_le_mul_of_nonneg_left (kinetic_ge_of_fourier_exterior k _ S hlowerModes
      (htailSupport u h)) ha.le).trans (weakForm_floor hA hell (ψ u))
    nlinarith only [h']
  obtain ⟨u,hu,huK⟩ := (present_iff_formPencil_kernel A hA E k).mp hp
  have hE : (weakForm A (ψ u) (ψ u)).re = E*‖(ψ u).val‖^2 := by
    have h := hform u
    change T u = 0 at huK
    rw [huK, inner_zero_right, Complex.zero_re] at h
    linarith
  have huM : 0 < ‖(ψ u).val‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (hmassNonzero u hu))
  constructor
  · intro hlt
    obtain ⟨z,hz⟩ := Inertia.kernel_mem_trials_of_nonpos_of_pos T hsymT J Subtype.val_injective O
      (fun z => (hlow z).trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hEl) (sq_nonneg _)))
      (fun z hz hO => (mul_pos (sub_pos.mpr hlt)
        (sq_pos_of_pos (norm_pos_iff.mpr (hmassNonzero z hz)))).trans_le (htail z hO)) u huK
    have hs : ∀ n ∉ S, mFourierCoeff (ψ u).val n = 0 := by
      rw [← hz]
      exact hlowSupport z
    have hkin := kinetic_le_of_fourier_support k (ψ u) S hupperModes hs
    have htop := weakForm_ceiling hA hupper (ψ u)
    have hmul := mul_le_mul_of_nonneg_right hEl huM.le
    have hcomp := mul_le_mul_of_nonneg_left hkin hb.le
    refine ⟨ψ u, hmassNonzero u hu, hs, ?_, ?_⟩
    · apply le_antisymm hkin
      apply le_of_mul_le_mul_left _ hb
      nlinarith only [hE, htop, hmul]
    · nlinarith only [hE, htop, hmul, hcomp]
  · intro hlt
    have hstrict (z : lowGraph 0 S) (hz : z ≠ 0) : (inner ℂ (J z) (T (J z))).re < 0 := by
      have hJ : J z ≠ 0 := fun h => hz (Subtype.ext h)
      have hm := sq_pos_of_pos (norm_pos_iff.mpr (hmassNonzero _ hJ))
      exact (hlow z).trans_lt (mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hm)
    have hO := Inertia.kernel_observed_zero_of_neg_of_nonneg T hsymT J O
      hstrict
      (fun z hz => (mul_nonneg (sub_nonneg.mpr hEr) (sq_nonneg _)).trans (htail z hz))
      u huK
    have hs := htailSupport u hO
    have hkin := kinetic_ge_of_fourier_exterior k (ψ u) S hlowerModes hs
    have hbottom := weakForm_floor hA hell (ψ u)
    have hmul := mul_le_mul_of_nonneg_right hEr huM.le
    have hcomp := mul_le_mul_of_nonneg_left hkin ha.le
    refine ⟨ψ u, hmassNonzero u hu, hs, ?_, ?_⟩
    · apply le_antisymm _ hkin
      apply le_of_mul_le_mul_left _ ha
      nlinarith only [hE, hbottom, hmul]
    · nlinarith only [hE, hbottom, hmul, hcomp]

end PeriodicAcoustic
