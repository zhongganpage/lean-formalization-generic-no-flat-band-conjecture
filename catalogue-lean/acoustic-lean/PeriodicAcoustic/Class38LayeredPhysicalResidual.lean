import PeriodicAcoustic.Class38LayeredPhysicalCross
import PeriodicAcoustic.InertiaBracket

/-! The physical weak-shell estimate with the exact squared-momentum divisor. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class38

attribute [local instance] circleHaarMeasureSpace

theorem layeredPhysical_residual_affine_cross (A : Field) (hA : BoundedField A)
    (hdiag : ∀ x i j, i ≠ j → A x i j = 0) {k l : Phase}
    (hli : ∀ i : Fin 3, i ≠ 1 → l i = k i) (m q : ℤ) (E : ℝ)
    (u : formGraph k) (v : formGraph l)
    (hu : physicalFirstChannel m (formGraphValue k u))
    (hv : physicalFirstChannel (m+q) (formGraphValue l v))
    (f g : CellL2)
    (hf : ∀ w : formGraph k, weakForm A (formGraphEquiv k w) (formGraphEquiv k u) =
      inner ℂ (formGraphValue k w) (f+(E : ℂ) • formGraphValue k u))
    (hg : ∀ w : formGraph l, weakForm A (formGraphEquiv l w) (formGraphEquiv l v) =
      inner ℂ (formGraphValue l w) (g+(E : ℂ) • formGraphValue l v)) :
    let h := 2*Real.pi*(m:ℝ)+k 1
    let h' := 2*Real.pi*((m+q:ℤ):ℝ)+l 1
    let C := characterL2Mul (firstChannelCharacter q)
    ((h'^2-h^2 : ℝ) : ℂ) * inner ℂ (formGraphValue l v) (fieldEntryCLM A hA 1 1 (C (formGraphValue k u))) =
      inner ℂ g (C (formGraphValue k u)) - inner ℂ (formGraphValue l v) (C f) := by
  dsimp only
  have hs (x : Cell) (i j : Fin 3) : A x i j = A x j i := by
    by_cases hij : i = j
    · subst j
      rfl
    · rw [hdiag x i j hij,hdiag x j i (Ne.symm hij)]
  have h := layeredPhysical_weakForm_affine_cross A hA hdiag hli m q u v hu hv
  dsimp only at h
  rw [← h,← Inertia.weakForm_conjugate hs, hg (transferFirstChannel k l q u),
    hf (transferFirstChannel l k (-q) v),inner_conj_symm,
    transferFirstChannel_value,transferFirstChannel_value,firstChannelCharacter_neg,
    ← characterL2Mul_inner_move]
  simp only [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,map_add,map_smul,Complex.conj_ofReal]
  ring

/-- The physical channel sandwich bound, with separate residual radii at
the two ends. The common last-direction term is cancelled in the weak
pairing, so no derivative of either material entry appears. -/
theorem layeredPhysical_residual_pairing_norm_le (A : Field) (hA : BoundedField A)
    (hdiag : ∀ x i j, i ≠ j → A x i j = 0) {k l : Phase}
    (hli : ∀ i : Fin 3, i ≠ 1 → l i = k i) (m q : ℤ) (E : ℝ)
    (u : formGraph k) (v : formGraph l)
    (hu : physicalFirstChannel m (formGraphValue k u))
    (hv : physicalFirstChannel (m+q) (formGraphValue l v))
    (f g : CellL2)
    (hf : ∀ w : formGraph k, weakForm A (formGraphEquiv k w) (formGraphEquiv k u) =
      inner ℂ (formGraphValue k w) (f+(E : ℂ) • formGraphValue k u))
    (hg : ∀ w : formGraph l, weakForm A (formGraphEquiv l w) (formGraphEquiv l v) =
      inner ℂ (formGraphValue l w) (g+(E : ℂ) • formGraphValue l v))
    {L L' : ℝ} (hfL : ‖f‖ ≤ L*‖formGraphValue k u‖) (hgL : ‖g‖ ≤ L'*‖formGraphValue l v‖) :
    let Δ := (2*Real.pi*((m+q:ℤ):ℝ)+l 1)^2-(2*Real.pi*(m:ℝ)+k 1)^2
    let C := characterL2Mul (firstChannelCharacter q)
    |Δ| * ‖inner ℂ (formGraphValue l v) (fieldEntryCLM A hA 1 1 (C (formGraphValue k u)))‖ ≤
      (L+L')*‖formGraphValue l v‖*‖formGraphValue k u‖ := by
  dsimp only
  have h := congrArg norm (layeredPhysical_residual_affine_cross A hA hdiag hli m q E u v hu hv f g hf hg)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs] at h
  rw [h]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)).trans ?_
  simp only [characterL2Mul_norm_eq]
  calc
    _ ≤ (L'*‖formGraphValue l v‖)*‖formGraphValue k u‖ +
        ‖formGraphValue l v‖*(L*‖formGraphValue k u‖) :=
      add_le_add (mul_le_mul_of_nonneg_right hgL (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hfL (norm_nonneg _))
    _ = _ := by ring

end PeriodicAcoustic.Class38
