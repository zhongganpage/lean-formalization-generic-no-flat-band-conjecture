import PeriodicAcoustic.ConstantThomasSymbol
import PeriodicAcoustic.FreePotential

/-! Thomas's argument with an arbitrary constant positive principal matrix. -/

noncomputable section

open Set UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

theorem constantThomas_injective_potential (B : Fin 3 → Fin 3 → ℝ)
    (hB : ∀ i j, B i j = B j i) (d : Phase)
    (hd : ∀ i, (∑ j, B i j * d j) = if i = 0 then 1 else 0)
    (W : CellL2 →L[ℂ] CellL2) (E τ : ℝ) (hτ : ‖W‖ < 2 * Real.pi * |τ|) :
    Function.Injective (complexPencilWithPotential (constantTensor B hB).field
      (constantTensor B hB).boundedField E W (constantThomasPhase d τ)) := by
  let A := constantTensor B hB
  let z := constantThomasPhase d τ
  let P := complexPencilWithPotential A.field A.boundedField E W z
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro u hu
  change P u = 0 at hu
  obtain ⟨T, hT, hTU⟩ := fourier_perturbation_norm_le W
  let f := formGraphValue 0 u
  apply formGraph_zero_of_value_zero 0 u
  change f = 0
  apply mFourierBasis.repr.injective
  rw [map_zero]
  refine eq_zero_of_diagonal_and_bounded_perturbation
    (fun n => complexConstantSymbol B z n - (E : ℂ)) (2 * Real.pi * |τ|)
    (constantThomas_symbol_lower B hB d hd τ E) T (hT.trans_lt hτ) _ ?_
  intro n
  have he : inner ℂ (fourierGraphMode n) (P u) = 0 := by rw [hu, inner_zero_right]
  change inner ℂ (fourierGraphMode n)
    (complexPencilWithPotential (constantTensor B hB).field (constantTensor B hB).boundedField E W z u) = 0 at he
  rw [inner_complexPencilWithPotential, constantTensor_inner_complexFormPencil,
    fourierGraphMode_value, ← HilbertBasis.repr_apply_apply] at he
  rw [hTU f]
  change _ = -(mFourierBasis.repr (W f) n)
  rw [mFourierBasis_repr]
  exact eq_neg_of_add_eq_zero_left he

theorem constantTensor_potential_omits (B : Fin 3 → Fin 3 → ℝ) (hB)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic (constantTensor B hB).field a)
    (W : CellL2 →L[ℂ] CellL2) (E : ℝ) :
    ∃ k, ¬ PresentWithPotential (constantTensor B hB).field W k E := by
  obtain ⟨d, hd⟩ := constantThomasDirection_exists B hB a ha hell
  let τ := (‖W‖ + 1)/(2*Real.pi)
  have hp : 0 < 2 * Real.pi := by positivity
  have ht : 0 < τ := div_pos (by positivity) hp
  have hτ : ‖W‖ < 2 * Real.pi * |τ| := by
    rw [abs_of_pos ht, mul_comm, div_mul_cancel₀ _ hp.ne']
    linarith
  by_contra! h
  apply not_all_real_kernels_of_complex_witness (constantTensor B hB).field
    (constantTensor B hB).boundedField a ha hell E W (constantThomasPhase d τ)
    (constantThomas_injective_potential B hB d hd W E τ hτ)
  intro k
  exact (presentWithPotential_iff_real_pencil (constantTensor B hB).field
    (constantTensor B hB).boundedField W E k).mp (h k)

theorem constantTensor_potential_omitted_in_open (B : Fin 3 → Fin 3 → ℝ) (hB)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic (constantTensor B hB).field a)
    (W : CellL2 →L[ℂ] CellL2) (E : ℝ) (U : Set Phase) (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ k ∈ U, ¬ PresentWithPotential (constantTensor B hB).field W k E :=
  potential_omitted_in_open_of_witness (constantTensor B hB).field
    (constantTensor B hB).boundedField a ha hell W E
    (constantTensor_potential_omits B hB a ha hell W E) U ho hne

end PeriodicAcoustic
