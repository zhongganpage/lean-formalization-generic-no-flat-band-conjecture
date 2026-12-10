import PeriodicAcoustic.PhysicalAnalyticPersistence
import PeriodicAcoustic.TrigWindow

/-! A finite number of observed negative directions and a strictly positive
complement exclude a kernel in the infinite-dimensional physical weak fibre.
This argument requires no enumeration of the infinite operator's eigenvalues. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Inertia

attribute [local instance] circleHaarMeasureSpace

/-- An m-dimensional negative trial space exhausts the available nonpositive
directions if the form is strictly positive on the kernel of m observations.
Taking the same finite vector space for trials and observations encodes the
dimension count. No positivity margin or Hilbert completeness is needed. -/
theorem kernel_zero_of_comparison {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    (T : H →ₗ[ℂ] H) (hT : T.IsSymmetric) (J : F →ₗ[ℂ] H) (O : H →ₗ[ℂ] F)
    (hneg : ∀ v : F, v ≠ 0 → (inner ℂ (J v) (T (J v))).re < 0)
    (hpos : ∀ x : H, x ≠ 0 → O x = 0 → 0 < (inner ℂ x (T x)).re)
    (u : H) (hu : T u = 0) : u = 0 := by
  have hinj : Function.Injective (O.comp J) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro y hy
    by_contra hn
    have h := hneg y hn
    have hJ : J y ≠ 0 := by intro hz; simp [hz] at h
    exact (not_lt_of_ge (hpos (J y) hJ hy).le) h
  obtain ⟨v, hv⟩ := LinearMap.injective_iff_surjective.mp hinj (O u)
  have hz : O (u - J v) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr hv.symm
  have hn : (inner ℂ (J v) (T (J v))).re ≤ 0 := by
    by_cases h : v = 0
    · simp [h]
    · exact (hneg v h).le
  have hcross : inner ℂ u (T (J v)) = 0 := by rw [← hT, hu, inner_zero_left]
  have hsub : (inner ℂ (u - J v) (T (u - J v))).re = (inner ℂ (J v) (T (J v))).re := by
    rw [map_sub, hu, zero_sub, inner_neg_right, inner_sub_left, hcross, zero_sub, neg_neg]
  have he : u - J v = 0 := by
    by_contra h
    exact (not_lt_of_ge hn) (hsub ▸ hpos _ h hz)
  have huv := sub_eq_zero.mp he
  by_cases h : v = 0
  · simpa [h] using huv
  · have hb := hneg v h
    rw [← huv, hu, inner_zero_right] at hb
    exact (lt_irrefl _ hb).elim

theorem weakForm_conjugate {A : Field} (hs : ∀ x i j, A x i j = A x j i)
    {k : Phase} (u v : FormVector k) : conj (weakForm A v u) = weakForm A u v := by
  unfold weakForm
  rw [← integral_conj]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  simp only [pairing, map_sum, map_mul, Complex.conj_ofReal, inner_conj_symm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs x j i]

/-- Symmetry of the physical real-phase Riesz representative. -/
theorem formPencil_symmetric (A : Field) (hA : BoundedField A)
    (hs : ∀ x i j, A x i j = A x j i) (E : ℝ) (k : Phase) :
    (formPencil A hA E k).toLinearMap.IsSymmetric := by
  intro u v
  change inner ℂ (formPencil A hA E k u) v = inner ℂ u (formPencil A hA E k v)
  rw [← inner_conj_symm (formPencil A hA E k u) v, inner_formPencil_physical, inner_formPencil_physical, map_sub,
    weakForm_conjugate hs, map_mul, Complex.conj_ofReal, inner_conj_symm]

private theorem formPencil_energy_antitone (A : Field) (hA : BoundedField A)
    (k : Phase) (u : formGraph 0) {l h : ℝ} (hl : l ≤ h) :
    (inner ℂ u (formPencil A hA h k u)).re ≤ (inner ℂ u (formPencil A hA l k u)).re := by
  simp only [inner_formPencil_physical, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_right hl
  rw [← RCLike.re_eq_complex_re, ← norm_sq_eq_re_inner]
  positivity

/-- The two endpoint comparisons exclude each energy in the closed window
at the same physical phase. The positive test is on all form-graph vectors
annihilated by the observations, including the entire exterior. -/
theorem omitted_of_comparisons {F : Type*} [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    (A : Field) (hA : BoundedField A) (hs : ∀ x i j, A x i j = A x j i)
    (k : Phase) (l h : ℝ) (J : F →ₗ[ℂ] formGraph 0) (O : formGraph 0 →ₗ[ℂ] F)
    (hneg : ∀ v : F, v ≠ 0 → (inner ℂ (J v) (formPencil A hA l k (J v))).re < 0)
    (hpos : ∀ u : formGraph 0, u ≠ 0 → O u = 0 → 0 < (inner ℂ u (formPencil A hA h k u)).re)
    (E : ℝ) (hE : E ∈ Set.Icc l h) : ¬ Present A k E := by
  rw [present_iff_formPencil_kernel A hA E k]
  rintro ⟨u, hu, hk⟩
  apply hu
  exact kernel_zero_of_comparison (formPencil A hA E k).toLinearMap (formPencil_symmetric A hA hs E k)
    J O (fun v hv => (formPencil_energy_antitone A hA k _ hE.1).trans_lt (hneg v hv))
    (fun x hx hxO => (hpos x hx hxO).trans_le (formPencil_energy_antitone A hA k _ hE.2)) u hk

end PeriodicAcoustic.Inertia
