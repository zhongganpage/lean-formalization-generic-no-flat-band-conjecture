import PeriodicAcoustic.Class41OpticalFreeResidual

/-! Counting free modes in a fixed energy band controls the dimension
of a subspace with a bounded Fourier residual. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace PeriodicAcoustic.Class44

open Class38

/-- For an entire shell transported by one injective linear map, the
free Fourier coefficients in the two-sided band give an injective
trace. This counts dimensions, including multiplicity. -/
theorem finrank_le_finset_of_residual
    {ι H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup X] [Module ℂ X]
    (b : HilbertBasis ι ℂ H) (d : ι → ℝ) (W : H →L[ℂ] H)
    (T : X →ₗ[ℂ] H) (hT : Function.Injective T) {E K R : ℝ} (hR : 0 ≤ R)
    (hK : R + ‖W‖ < K) (S : Finset ι)
    (hSupport : ∀ u i, i ∉ S → |d i-E| ≤ K → b.repr (T u) i = 0)
    (hRow : ∀ u, ∃ f, DiagonalResidualRow b d W E (T u) f ∧ ‖f‖ ≤ R*‖T u‖) :
    Module.finrank ℂ X ≤ S.card := by
  classical
  let C : X →ₗ[ℂ] (S → ℂ) :=
    { toFun := fun u i => b.repr (T u) i.1
      map_add' := by intros; funext i; simp
      map_smul' := by intros; funext i; simp }
  have hC : Function.Injective C := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    obtain ⟨f,hf,hfNorm⟩ := hRow u
    have hcoeff (i : ι) : K*‖b.repr (T u) i‖ ≤ ‖b.repr (f-W (T u)) i‖ := by
      by_cases hi : |d i-E| ≤ K
      · have hz : b.repr (T u) i = 0 := by
          by_cases hs : i ∈ S
          · exact congrFun hu ⟨i,hs⟩
          · exact hSupport u i hs hi
        rw [hz,norm_zero,mul_zero]
        exact norm_nonneg _
      · have h := hf i
        have he : b.repr (f-W (T u)) i = ((d i-E : ℝ) : ℂ)*b.repr (T u) i := by
          simp only [map_sub,lp.coeFn_sub,Pi.sub_apply]
          linear_combination -h
        rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge hi)) (norm_nonneg _)
    have hK₀ : 0 ≤ K := (add_nonneg hR (norm_nonneg _)).trans hK.le
    have hNorm : ‖(K : ℂ) • b.repr (T u)‖ ≤ ‖b.repr (f-W (T u))‖ := by
      apply lp.norm_mono (by norm_num)
      intro i
      simpa only [lp.coeFn_smul,Pi.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg hK₀] using hcoeff i
    have hLower : K*‖T u‖ ≤ ‖f-W (T u)‖ := by
      simpa only [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hK₀,
        LinearIsometryEquiv.norm_map] using hNorm
    have hUpper := (norm_sub_le f (W (T u))).trans (add_le_add hfNorm (W.le_opNorm (T u)))
    by_contra hne
    have hTu : T u ≠ 0 := fun h => hne (hT (h.trans (map_zero T).symm))
    have hstrict := mul_lt_mul_of_pos_right hK (norm_pos_iff.mpr hTu)
    rw [add_mul] at hstrict
    exact hstrict.not_ge (hLower.trans hUpper)
  simpa only [Module.finrank_pi,Fintype.card_coe] using LinearMap.finrank_le_finrank_of_injective hC

/-- A bounded residual on the whole Fourier space bounds the rank by
the cardinality of its two-sided free band. -/
theorem finrank_le_freeBand_of_residual
    {ι H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup X] [Module ℂ X]
    (b : HilbertBasis ι ℂ H) (d : ι → ℝ) (W : H →L[ℂ] H)
    (T : X →ₗ[ℂ] H) (hT : Function.Injective T) {E K R : ℝ} (hR : 0 ≤ R)
    (hK : R + ‖W‖ < K) (finiteBand : Set.Finite {i : ι | |d i-E| ≤ K})
    (hRow : ∀ u, ∃ f, DiagonalResidualRow b d W E (T u) f ∧ ‖f‖ ≤ R*‖T u‖) :
    Module.finrank ℂ X ≤ finiteBand.toFinset.card := by
  exact finrank_le_finset_of_residual b d W T hT hR hK finiteBand.toFinset
    (fun _ i hn hi => (hn (finiteBand.mem_toFinset.mpr hi)).elim) hRow

/-- The actual diagonal plus bounded potential shell injects into its
two-sided free band, using the common centered residual on the shell. -/
theorem diagonalCoefficientShell_finrank_le_freeBand
    {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis ι ℂ H) (d : ι → ℝ) (W : H →L[ℂ] H)
    (hW : W.toLinearMap.IsSymmetric) {E L K : ℝ} (hL : 0 ≤ L) (hK : L + ‖W‖ < K)
    (finiteBand : Set.Finite {i : ι | |d i-E| ≤ K}) :
    Module.finrank ℂ (diagonalCoefficientShell b d W E L) ≤ finiteBand.toFinset.card := by
  let S := diagonalCoefficientShell b d W E L
  exact finrank_le_freeBand_of_residual b d W S.subtype Subtype.val_injective hL hK finiteBand
    (fun u => diagonalCoefficientShell_residual b d W hW E hL u.property)

end PeriodicAcoustic.Class44
