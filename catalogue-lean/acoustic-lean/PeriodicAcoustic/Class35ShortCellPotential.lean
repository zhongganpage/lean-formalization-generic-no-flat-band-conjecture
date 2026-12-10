import PeriodicAcoustic.Class35ShortCellFibre
import PeriodicAcoustic.MarkedAxisAlignment

/-! A periodic potential and density preserve the short-cell character decomposition. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class35

open Class37 Class38 Class43

attribute [local instance] circleHaarMeasureSpace

theorem potentialOperator_shortCellL2 (m : ℕ) (j : Fin m) (V : Cell → ℝ) (hV : Continuous V)
    (u : CellL2) :
    potentialOperator (V ∘ axialCoverCell m)
        (continuous_boundedPotential (hV.comp (axialCoverCell_continuous m))) (shortCellL2 m j u) =
      shortCellL2 m j (potentialOperator V (continuous_boundedPotential hV) u) := by
  apply Lp.ext
  let h := axialCoverCell_measurePreserving m (Nat.zero_lt_of_lt j.isLt)
  let hL := continuous_boundedPotential (hV.comp (axialCoverCell_continuous m))
  let hS := continuous_boundedPotential hV
  filter_upwards [shortCellL2_ae m j u, potentialOperator_ae _ hL (shortCellL2 m j u),
    shortCellL2_ae m j (potentialOperator V hS u),
    h.quasiMeasurePreserving.ae (potentialOperator_ae V hS u)] with x hx hy hw ht
  rw [hy, hx, hw, ht]
  simp only [Function.comp_apply]
  ring

private theorem shortCellL2_inner (m : ℕ) (a j : Fin m) (v u : CellL2) :
    inner ℂ (shortCellL2 m a v) (shortCellL2 m j u) = if a = j then inner ℂ v u else 0 := by
  split_ifs with h
  · subst j
    let r := axialSectorCharacter (a.val : ℤ)
    let P : CellL2 →ₗᵢ[ℂ] CellL2 :=
      Lp.compMeasurePreservingₗᵢ ℂ _ (axialCoverCell_measurePreserving m (Nat.zero_lt_of_lt a.isLt))
    have hinv : characterL2Mul (-r) (characterL2Mul r (P v)) = P v := by
      apply mFourierBasis.repr.injective
      apply lp.ext
      funext n
      simp only [mFourierBasis_repr, characterL2Mul_coeff, sub_neg_eq_add, add_sub_cancel_right]
    change inner ℂ (characterL2Mul r (P v)) (characterL2Mul r (P u)) = _
    rw [characterL2Mul_inner_move, hinv]
    exact P.inner_map_map _ _
  · have hsum := hasSum_prod_mFourierCoeff (shortCellL2 m a v) (shortCellL2 m j u)
    have hz (n : Index) : conj (mFourierCoeff (shortCellL2 m a v) n) *
        mFourierCoeff (shortCellL2 m j u) n = 0 := by
      by_cases hn : n ∈ range (shortCellLabel m a)
      · have hm : n ∉ range (shortCellLabel m j) := by
          intro hh
          rw [shortCellLabel_range] at hn hh
          exact h (Fin.ext (by exact_mod_cast hn.symm.trans hh))
        rw [shortCellL2_coeff_outside _ _ _ _ hm, mul_zero]
      · rw [shortCellL2_coeff_outside _ _ _ _ hn, map_zero, zero_mul]
    simp_rw [hz] at hsum
    simpa only [L2.inner_def, RCLike.inner_apply', tsum_zero] using hsum.tsum_eq.symm

private abbrev shortCellComponent (m : ℕ) (b c : Fin 2 → ℝ) (s : ℝ)
    (u : FormVector (linkedPhase b c s)) (j : Fin m) : FormVector (linkedPhase b c s) :=
  shortCellFormLift m j b c s (shortCellFormRestriction m j b c s u)

private theorem shortCellComponent_val_sum (m : ℕ) (hm : 0 < m) (b c : Fin 2 → ℝ)
    (s : ℝ) (u : FormVector (linkedPhase b c s)) :
    ∑ j : Fin m, (shortCellComponent m b c s u j).val = u.val :=
  shortCellL2_sum m hm u.val

private theorem shortCellComponent_grad_sum (m : ℕ) (hm : 0 < m) (b c : Fin 2 → ℝ)
    (s : ℝ) (u : FormVector (linkedPhase b c s)) (i : Fin 3) :
    ∑ j : Fin m, (shortCellComponent m b c s u j).grad i = u.grad i := by
  convert shortCellL2_sum m hm (u.grad i) using 1
  apply Finset.sum_congr rfl
  intro j _
  have hn : (shortCellScale m i : ℂ) ≠ 0 := by
    refine Fin.cases ?_ (fun a => ?_) i
    · simpa [shortCellScale] using
        (show (m : ℂ) ≠ 0 by exact_mod_cast hm.ne')
    · simp [shortCellScale]
  simp only [shortCellComponent, shortCellFormLift, shortCellFormRestriction, map_smul,
    smul_smul, mul_inv_cancel₀ hn, one_smul]

private def zeroEnergyForm {k : Phase} (A : Field) (W : CellL2 →L[ℂ] CellL2)
    (v u : FormVector k) : ℂ :=
  weakForm A v u + inner ℂ v.val (W u.val)

private theorem presentWithPotential_zero_iff (A : Field) (W : CellL2 →L[ℂ] CellL2) (k : Phase) :
    PresentWithPotential A W k 0 ↔
      ∃ u : FormVector k, u.val ≠ 0 ∧ ∀ v : FormVector k, zeroEnergyForm A W v u = 0 := by
  simp only [PresentWithPotential, Complex.ofReal_zero, zero_mul, zeroEnergyForm]

private theorem zeroEnergyForm_sum_right (m : ℕ) (hm : 0 < m) (b c : Fin 2 → ℝ) (s : ℝ)
    (A : Field) (hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2)
    (v u : FormVector (linkedPhase b c s)) :
    zeroEnergyForm A W v u = ∑ j : Fin m, zeroEnergyForm A W v (shortCellComponent m b c s u j) := by
  simp only [zeroEnergyForm, weakForm_eq_fieldEntryCLM A hA, Finset.sum_add_distrib]
  congr 1
  · calc
      _ = ∑ i, ∑ k, ∑ j : Fin m, inner ℂ (v.grad i)
          (fieldEntryCLM A hA i k ((shortCellComponent m b c s u j).grad k)) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro k _
        rw [← shortCellComponent_grad_sum m hm b c s u k, map_sum, inner_sum]
      _ = ∑ i, ∑ j : Fin m, ∑ k, inner ℂ (v.grad i)
          (fieldEntryCLM A hA i k ((shortCellComponent m b c s u j).grad k)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  · conv_lhs => rw [← shortCellComponent_val_sum m hm b c s u, map_sum, inner_sum]

private theorem zeroEnergyForm_sum_left (m : ℕ) (hm : 0 < m) (b c : Fin 2 → ℝ) (s : ℝ)
    (A : Field) (hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2)
    (v u : FormVector (linkedPhase b c s)) :
    zeroEnergyForm A W v u = ∑ j : Fin m, zeroEnergyForm A W (shortCellComponent m b c s v j) u := by
  simp only [zeroEnergyForm, weakForm_eq_fieldEntryCLM A hA, Finset.sum_add_distrib]
  congr 1
  · calc
      _ = ∑ i, ∑ k, ∑ j : Fin m, inner ℂ ((shortCellComponent m b c s v j).grad i)
          (fieldEntryCLM A hA i k (u.grad k)) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro k _
        rw [← shortCellComponent_grad_sum m hm b c s v i, sum_inner]
      _ = ∑ i, ∑ j : Fin m, ∑ k, inner ℂ ((shortCellComponent m b c s v j).grad i)
          (fieldEntryCLM A hA i k (u.grad k)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  · conv_lhs => rw [← shortCellComponent_val_sum m hm b c s v, sum_inner]

/-- Any two zero-order operators intertwined by all the short-cell embeddings
give the same short-cell character decomposition as the principal form. -/
theorem presentWithIntertwinedPotential_axialCover_iff_shortCell (m : ℕ) (hm : 0 < m)
    (A : Field) (hA : ∀ i j, Continuous fun x => A x i j) (Wlong Wshort : CellL2 →L[ℂ] CellL2)
    (hW : ∀ (j : Fin m) (u : CellL2),
      Wlong (shortCellL2 m j u) = shortCellL2 m j (Wshort u))
    (b c : Fin 2 → ℝ) (s : ℝ) :
    PresentWithPotential (fun x => A (axialCoverCell m x)) Wlong (linkedPhase b c s) 0 ↔
      ∃ j : Fin m, PresentWithPotential (shortCellScaledField m A) Wshort
        (shortCellLinkedPhase m j b c s) 0 := by
  let B : Field := fun x => A (axialCoverCell m x)
  let hB := continuous_boundedField (A := B) fun i j => (hA i j).comp (axialCoverCell_continuous m)
  have hdiag (j : Fin m) (v u : FormVector (shortCellLinkedPhase m j b c s)) :
      zeroEnergyForm B Wlong (shortCellFormLift m j b c s v) (shortCellFormLift m j b c s u) =
        zeroEnergyForm (shortCellScaledField m A) Wshort v u := by
    simp only [zeroEnergyForm, B, shortCellFormLift_weakForm_same m j b c s A hA]
    change _ + inner ℂ (shortCellL2 m j v.val) (Wlong (shortCellL2 m j u.val)) = _
    rw [hW, shortCellL2_inner, ite_eq_left rfl]
  have hcross (a j : Fin m) (haj : a ≠ j) (v : FormVector (shortCellLinkedPhase m a b c s))
      (u : FormVector (shortCellLinkedPhase m j b c s)) :
      zeroEnergyForm B Wlong (shortCellFormLift m a b c s v) (shortCellFormLift m j b c s u) = 0 := by
    simp only [zeroEnergyForm, B, shortCellFormLift_weakForm_other m a j haj b c s A hA]
    change 0 + inner ℂ (shortCellL2 m a v.val) (Wlong (shortCellL2 m j u.val)) = _
    rw [hW, shortCellL2_inner, ite_eq_right haj, zero_add]
  change PresentWithPotential B Wlong _ 0 ↔ _
  simp only [presentWithPotential_zero_iff]
  constructor
  · rintro ⟨u, hu, he⟩
    obtain ⟨j, hj⟩ : ∃ j : Fin m, shortCellL2Restriction m j u.val ≠ 0 := by
      by_contra! h
      apply hu
      rw [← shortCellL2_sum m hm u.val]
      simp [h]
    refine ⟨j, shortCellFormRestriction m j b c s u, hj, fun v => ?_⟩
    have hv := he (shortCellFormLift m j b c s v)
    rw [zeroEnergyForm_sum_right m hm b c s B hB, Finset.sum_eq_single j] at hv
    · exact (hdiag j v _).symm.trans hv
    · intro a _ ha
      exact hcross j a ha.symm v _
    · simp
  · rintro ⟨j, u, hu, he⟩
    refine ⟨shortCellFormLift m j b c s u, ?_, fun v => ?_⟩
    · intro h
      change shortCellL2 m j u.val = 0 at h
      apply hu
      apply mFourierBasis.repr.injective
      apply lp.ext
      funext n
      have heq := shortCellL2_coeff_image m j u.val n
      rw [h] at heq
      simpa only [mFourierBasis_repr, ← coefficientCLM_apply, map_zero, lp.coeFn_zero,
        Pi.zero_apply] using heq.symm
    · rw [zeroEnergyForm_sum_left m hm b c s B hB, Finset.sum_eq_single j]
      · exact (hdiag j _ u).trans (he _)
      · intro a _ ha
        exact hcross a j ha _ u
      · simp

/-- The character spectra of an axial cover have the same potential and mass
in short-cell coordinates, while the principal form uses the scaled field. -/
theorem presentWithPotentialAndMass_axialCover_iff_shortCell (m : ℕ) (hm : 0 < m)
    (A : Field) (hA : ∀ i j, Continuous fun x => A x i j)
    (V ρ : Cell → ℝ) (hV : Continuous V) (hρ : Continuous ρ)
    (b c : Fin 2 → ℝ) (s E : ℝ) :
    PresentWithPotentialAndMass (fun x => A (axialCoverCell m x))
      (potentialOperator (V ∘ axialCoverCell m)
        (continuous_boundedPotential (hV.comp (axialCoverCell_continuous m))))
      (potentialOperator (ρ ∘ axialCoverCell m)
        (continuous_boundedPotential (hρ.comp (axialCoverCell_continuous m)))) (linkedPhase b c s) E ↔
    ∃ j : Fin m, PresentWithPotentialAndMass (shortCellScaledField m A)
      (potentialOperator V (continuous_boundedPotential hV))
      (potentialOperator ρ (continuous_boundedPotential hρ)) (shortCellLinkedPhase m j b c s) E := by
  simp only [presentWithPotentialAndMass_iff]
  apply presentWithIntertwinedPotential_axialCover_iff_shortCell m hm A hA _ _ _ b c s
  intro j u
  simp only [sub_apply, smul_apply, map_sub, map_smul]
  rw [potentialOperator_shortCellL2 m j V hV, potentialOperator_shortCellL2 m j ρ hρ]

/-- For a stationary principal field, the potential and mass may vary along
the short cell. A transversely dependent multiplier is fixed by the cover. -/
theorem presentWithPotentialAndMass_stationary_axialCover_iff_shortCell (m : ℕ) (hm : 0 < m)
    (α : Cell → ℝ) (hα : Continuous α)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j)
    (V ρ : Cell → ℝ) (hV : Continuous V) (hρ : Continuous ρ)
    (b c : Fin 2 → ℝ) (s E : ℝ) :
    PresentWithPotentialAndMass (stationaryField (α ∘ axialCoverCell m) G c)
      (potentialOperator (V ∘ axialCoverCell m)
        (continuous_boundedPotential (hV.comp (axialCoverCell_continuous m))))
      (potentialOperator (ρ ∘ axialCoverCell m)
        (continuous_boundedPotential (hρ.comp (axialCoverCell_continuous m)))) (linkedPhase b c s) E ↔
    ∃ j : Fin m, PresentWithPotentialAndMass
      (stationaryField (fun x => (m : ℝ)^2 * α x) G (fun i => (m : ℝ) * c i))
      (potentialOperator V (continuous_boundedPotential hV))
      (potentialOperator ρ (continuous_boundedPotential hρ)) (shortCellLinkedPhase m j b c s) E := by
  have hcover : (fun x => stationaryField α G c (axialCoverCell m x)) =
      stationaryField (α ∘ axialCoverCell m) G c := by
    have ht (x : Cell) : transversePoint (axialCoverCell m x) = transversePoint x := by
      funext i
      fin_cases i <;> rfl
    funext x i j
    simp only [stationaryField, ht, Function.comp_apply]
  simpa only [hcover, shortCellScaledField_stationary] using
    presentWithPotentialAndMass_axialCover_iff_shortCell m hm _
      (stationaryField_continuous α G c hα hG) V ρ hV hρ b c s E

end PeriodicAcoustic.Class35
