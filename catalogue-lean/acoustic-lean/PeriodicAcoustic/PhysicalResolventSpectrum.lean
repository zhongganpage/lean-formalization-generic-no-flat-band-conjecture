import PeriodicAcoustic.PhysicalAffineCluster
import PeriodicAcoustic.WholeSpaceDirectIntegral
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-! The common spectral window of the bounded reference resolvents and
the correspondence with physical weak fibre energies. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace PeriodicAcoustic

variable (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)

theorem wholeSpaceResolvent_norm_le_one : ‖wholeSpaceResolvent A hA a ha hell‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [← periodicWholeSpaceBlochEquiv.norm_map, wholeSpaceResolvent_bloch, ← periodicWholeSpaceBlochEquiv.norm_map f]
  exact (referenceResolventSection A hA a ha hell).le_of_opNorm_le
    (referenceResolventSection_norm_le_one A hA a ha hell) _

theorem wholeSpaceResolvent_re_inner_nonneg (f : WholeSpaceL2) :
    0 ≤ (inner ℂ f (wholeSpaceResolvent A hA a ha hell f)).re := by
  obtain ⟨u, hu, hw⟩ := wholeSpaceResolvent_weak_equation A hA a ha hell f
  have h := congrArg Complex.re (hw u)
  rw [Complex.add_re] at h
  rw [← hu, ← inner_conj_symm f (wholeSpaceGraphValue u), Complex.conj_re, ← h]
  have he := wholeSpaceEnergyForm_floor A hA hell (wholeSpaceGraphData u)
  exact add_nonneg ((mul_nonneg ha.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans he)
    (inner_self_nonneg (𝕜 := ℂ))

theorem wholeSpaceResolvent_spectrum_subset_Icc (hs : ∀ x i j, A x i j = A x j i) :
    spectrum ℝ (wholeSpaceResolvent A hA a ha hell) ⊆ Icc 0 1 := by
  have hR : 0 ≤ wholeSpaceResolvent A hA a ha hell := ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (ContinuousLinearMap.isPositive_def.mpr ⟨wholeSpaceResolvent_symmetric A hA hs a ha hell,
      fun v => by
        change 0 ≤ (inner ℂ (wholeSpaceResolvent A hA a ha hell v) v).re
        rw [← inner_conj_symm _ v, Complex.conj_re]
        exact wholeSpaceResolvent_re_inner_nonneg A hA a ha hell v⟩)
  intro r hr
  have hr₀ : 0 ≤ r := spectrum_nonneg_of_nonneg hR hr
  have hr₁ := (spectrum.norm_le_norm_mul_of_mem hr).trans
    (mul_le_mul (wholeSpaceResolvent_norm_le_one A hA a ha hell)
      (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := WholeSpaceL2)) (norm_nonneg _) zero_le_one)
  exact ⟨hr₀, by simpa [Real.norm_eq_abs,abs_of_nonneg hr₀] using hr₁⟩

theorem fibreResolvent_spectrum_subset_Icc (hs : ∀ x i j, A x i j = A x j i) (k : Phase) :
    spectrum ℝ (fibreResolvent A hA a ha hell k) ⊆ Icc 0 1 := by
  have hR : 0 ≤ fibreResolvent A hA a ha hell k := ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (ContinuousLinearMap.isPositive_def'.mpr ⟨fibreResolvent_isSelfAdjoint A hA hs a ha hell k,
      fun v => by
        change 0 ≤ (inner ℂ (fibreResolvent A hA a ha hell k v) v).re
        rw [← inner_conj_symm _ v, Complex.conj_re]
        exact fibreResolvent_re_inner_nonneg A hA a ha hell k v⟩)
  intro r hr
  have hr₀ : 0 ≤ r := spectrum_nonneg_of_nonneg hR hr
  have hr₁ := (spectrum.norm_le_norm_mul_of_mem hr).trans
    (mul_le_mul (norm_fibreResolvent_le_one A hA a ha hell k)
      (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := CellL2)) (norm_nonneg _) zero_le_one)
  exact ⟨hr₀, by simpa [Real.norm_eq_abs,abs_of_nonneg hr₀] using hr₁⟩

theorem mem_fibreResolvent_spectrum_iff_present (k : Phase)
    {r : ℝ} (hr : r ≠ 0) :
    r ∈ spectrum ℝ (fibreResolvent A hA a ha hell k) ↔ Present A k (r⁻¹ - 1) := by
  have hc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have henergy : ((r⁻¹-1 : ℝ) : ℂ) + 1 = (r : ℂ)⁻¹ := by push_cast; ring
  rw [present_iff_fibreResolvent_eigenvalue A hA a ha hell k _ (henergy ▸ inv_ne_zero hc)]
  rw [henergy,inv_inv,(isCompactOperator_fibreResolvent A hA a ha hell k).hasEigenvalue_iff_mem_spectrum hc]
  exact (spectrum.algebraMap_mem_iff ℂ).symm

end PeriodicAcoustic
