import PeriodicAcoustic.PotentialFibre
import PeriodicAcoustic.ThomasDiagonal

/-! Thomas's argument for the constant Laplacian and a bounded zero-order term. -/

noncomputable section

open MeasureTheory UnitAddTorus Set
open scoped BigOperators InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

private theorem identity_boundedField : BoundedField identityField where
  measurable i j := aestronglyMeasurable_const
  bound := ⟨1, fun i j => Filter.Eventually.of_forall fun _ => by
    by_cases h : i = j <;> simp [identityField, h]⟩

private theorem identity_elliptic : RealElliptic identityField 1 := by
  intro x v
  simp [identityField, ite_mul, sq]

private theorem identity_multiplier (i j : Fin 3) (f : CellL2) :
    fieldEntryCLM identityField identity_boundedField i j f = if i = j then f else 0 := by
  by_cases hij : i = j
  · rw [ite_eq_left hij]
    apply Lp.ext
    filter_upwards [fieldEntryCLM_ae identityField identity_boundedField i j f] with x hx
    rw [hx]
    simp [identityField, hij]
  · rw [ite_eq_right hij]
    apply Lp.ext
    filter_upwards [fieldEntryCLM_ae identityField identity_boundedField i j f,
      Lp.coeFn_zero (α := Cell) (E := ℂ) (p := 2) (μ := volume)] with x hx hz
    rw [hx, hz]
    simp [identityField, hij]

private def freeGraphMode (n : Index) : formGraph 0 :=
  (formGraphEquiv 0).symm (modeVector 0 n)

private theorem freeGraphMode_val (n : Index) :
    formGraphValue 0 (freeGraphMode n) = mFourierBasis (d := Fin 3) n := rfl

private theorem freeGraphMode_grad (n : Index) (j : Fin 3) :
    formGraphGrad 0 j (freeGraphMode n) =
      (momentum 0 n j : ℂ) • mFourierBasis (d := Fin 3) n := rfl

private theorem inner_mFourierBasis_grad (n : Index) (j : Fin 3) (u : formGraph 0) :
    inner ℂ (mFourierBasis (d := Fin 3) n) (formGraphGrad 0 j u) =
      (momentum 0 n j : ℂ) * mFourierCoeff (formGraphValue 0 u) n := by
  rw [← HilbertBasis.repr_apply_apply, mFourierBasis_repr]
  exact (formGraphEquiv 0 u).grad_coeff j n

private theorem freeFormPencil_row (E : ℝ) (z : Fin 3 → ℂ) (n : Index) (u : formGraph 0) :
    inner ℂ (freeGraphMode n) (complexFormPencil identityField identity_boundedField E z u) =
      (complexFreeSymbol z n - (E : ℂ)) * mFourierCoeff (formGraphValue 0 u) n := by
  rw [inner_complexFormPencil, freeGraphMode_val]
  have hdiag (i j : Fin 3) :
      inner ℂ (formGraphGrad 0 i (freeGraphMode n) + conj (z i) • mFourierBasis n)
        (fieldEntryCLM identityField identity_boundedField i j
          (formGraphGrad 0 j u + z j • formGraphValue 0 u)) =
      if j = i then ((momentum 0 n i : ℂ) + z i)^2 *
        mFourierCoeff (formGraphValue 0 u) n else 0 := by
    rw [identity_multiplier]
    by_cases h : j = i
    · subst j
      rw [ite_eq_left rfl, ite_eq_left rfl, freeGraphMode_grad, ← add_smul, inner_smul_left, map_add,
        Complex.conj_ofReal, Complex.conj_conj, inner_add_right, inner_smul_right,
        inner_mFourierBasis_grad, ← HilbertBasis.repr_apply_apply, mFourierBasis_repr]
      ring
    · simp only [ite_eq_right h, ite_eq_right (Ne.symm h), inner_zero_right]
  simp_rw [hdiag, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← HilbertBasis.repr_apply_apply, mFourierBasis_repr]
  simp only [complexFreeSymbol, momentum, Pi.zero_apply, add_zero, sub_mul, Finset.sum_mul]

theorem fourier_perturbation_norm_le (W : CellL2 →L[ℂ] CellL2) :
    ∃ T : FourierL2 →L[ℂ] FourierL2,
      ‖T‖ ≤ ‖W‖ ∧ ∀ u : CellL2, T (mFourierBasis.repr u) = -mFourierBasis.repr (W u) := by
  let U := (mFourierBasis (d := Fin 3)).repr.toContinuousLinearEquiv
  let T := -(U.toContinuousLinearMap.comp (W.comp U.symm.toContinuousLinearMap))
  refine ⟨T, ?_, fun u => ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg W)
    intro f
    change ‖-(U (W (U.symm f)))‖ ≤ _
    rw [norm_neg]
    change ‖mFourierBasis.repr (W (mFourierBasis.repr.symm f))‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    simpa only [LinearIsometryEquiv.norm_map] using W.le_opNorm (mFourierBasis.repr.symm f)
  · change -(U (W (U.symm (U u)))) = -(U (W u))
    rw [U.symm_apply_apply]

/-- At a sufficiently large Thomas phase the weak complex pencil of the
Laplacian plus any bounded zero-order operator is injective. -/
theorem thomas_injective_free_potential (W : CellL2 →L[ℂ] CellL2) (E τ : ℝ)
    (hτ : ‖W‖ < 2 * Real.pi * |τ|) :
    Function.Injective (complexPencilWithPotential identityField identity_boundedField E W (thomasPhase τ)) := by
  let P := complexPencilWithPotential identityField identity_boundedField E W (thomasPhase τ)
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro u hu
  change P u = 0 at hu
  obtain ⟨T, hT, hTU⟩ := fourier_perturbation_norm_le W
  let f := formGraphValue 0 u
  let c := mFourierBasis.repr f
  apply formGraph_zero_of_value_zero 0 u
  change f = 0
  apply mFourierBasis.repr.injective
  rw [map_zero]
  apply thomas_eq_zero_of_bounded_perturbation τ E T (hT.trans_lt hτ)
  intro n
  have he : inner ℂ (freeGraphMode n) (P u) = 0 := by rw [hu, inner_zero_right]
  change inner ℂ (freeGraphMode n)
    (complexPencilWithPotential identityField identity_boundedField E W (thomasPhase τ) u) = 0 at he
  rw [inner_complexPencilWithPotential, freeFormPencil_row,
    freeGraphMode_val, ← HilbertBasis.repr_apply_apply] at he
  rw [hTU f]
  change _ = -(mFourierBasis.repr (W f) n)
  rw [mFourierBasis_repr]
  exact eq_neg_of_add_eq_zero_left he

/-- For each real energy some real weak fibre of the periodic Laplacian
with the bounded zero-order term omits that energy. -/
theorem laplacian_potential_omits (W : CellL2 →L[ℂ] CellL2) (E : ℝ) :
    ∃ k, ¬ PresentWithPotential identityField W k E := by
  let τ := (‖W‖ + 1)/(2*Real.pi)
  have hp : 0 < 2 * Real.pi := by positivity
  have ht : 0 < τ := div_pos (by positivity) hp
  have hτ : ‖W‖ < 2 * Real.pi * |τ| := by
    rw [abs_of_pos ht, mul_comm, div_mul_cancel₀ _ hp.ne']
    linarith
  by_contra! h
  apply not_all_real_kernels_of_complex_witness identityField identity_boundedField 1 zero_lt_one
    identity_elliptic E W (thomasPhase τ) (thomas_injective_free_potential W E τ hτ)
  intro k
  exact (presentWithPotential_iff_real_pencil identityField identity_boundedField W E k).mp (h k)

/-- Every open phase region contains a weak fibre omitting the prescribed
energy of the Laplacian with its bounded zero-order term. -/
theorem laplacian_potential_omitted_in_open (W : CellL2 →L[ℂ] CellL2) (E : ℝ)
    (U : Set Phase) (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ k ∈ U, ¬ PresentWithPotential identityField W k E :=
  potential_omitted_in_open_of_witness identityField identity_boundedField 1 zero_lt_one
    identity_elliptic W E (laplacian_potential_omits W E) U ho hne

theorem laplacian_periodic_potential_omitted_in_open (V : Cell → ℝ) (hV : BoundedPotential V)
    (E : ℝ) (U : Set Phase) (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ k ∈ U, ¬ PresentWithPotential identityField (potentialOperator V hV) k E :=
  laplacian_potential_omitted_in_open (potentialOperator V hV) E U ho hne

end PeriodicAcoustic
