import PeriodicAcoustic.Class42WoundPhysicalWindow

/-! Shifting the fast origin by a slow integer winding reindexes the
physical family while preserving smoothness and mean zero. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class42

open Class35 Class43

attribute [local instance] circleHaarMeasureSpace

def translatedFastProfile (M : ℕ) (β : TransverseFastCell → ℝ) (z : TransverseFastCell) : ℝ :=
  β (transverseFastPoint (z ∘ Sum.inr) (fun j => z (Sum.inl j) + M • z (Sum.inr j.succ)))

theorem translatedFastProfile_smooth (M : ℕ) {β : TransverseFastCell → ℝ}
    (hβ : ContDiff ℝ ∞ (β ∘ transverseFastProjection)) :
    ContDiff ℝ ∞ (translatedFastProfile M β ∘ transverseFastProjection) := by
  let A (x : (Fin 2 ⊕ Fin 3) → ℝ) : (Fin 2 ⊕ Fin 3) → ℝ :=
    Sum.elim (fun j => x (Sum.inl j) + (M : ℝ)*x (Sum.inr j.succ)) (x ∘ Sum.inr)
  have hA : ContDiff ℝ ∞ A := by
    apply contDiff_pi.mpr
    intro i
    cases i with
    | inl j => exact (contDiff_apply ℝ ℝ _).add (contDiff_const.mul (contDiff_apply ℝ ℝ _))
    | inr j => exact contDiff_apply ℝ ℝ _
  have h : translatedFastProfile M β ∘ transverseFastProjection =
      (β ∘ transverseFastProjection) ∘ A := by
    funext x
    apply congrArg β
    funext i
    cases i with
    | inl j =>
      change (x (Sum.inl j) : UnitAddCircle) + M • (x (Sum.inr j.succ) : UnitAddCircle) =
        ((x (Sum.inl j) + (M : ℝ)*x (Sum.inr j.succ) : ℝ) : UnitAddCircle)
      rw [AddCircle.coe_add,← nsmul_eq_mul,AddCircle.coe_nsmul]
    | inr j => rfl
  rw [h]
  exact hβ.comp hA

theorem translatedFastProfile_mean (M : ℕ) {β : TransverseFastCell → ℝ}
    (hMean : ∀ x : Cell, (∫ u : TransverseCell, β (transverseFastPoint x u)) = 0) :
    ∀ x : Cell, (∫ u : TransverseCell, translatedFastProfile M β (transverseFastPoint x u)) = 0 := by
  intro x
  change (∫ u : TransverseCell, β (transverseFastPoint x (u + M • transversePoint x))) = 0
  let _ : (volume : Measure UnitAddCircle).IsAddHaarMeasure :=
    inferInstanceAs AddCircle.haarAddCircle.IsAddHaarMeasure
  exact (integral_add_right_eq_self (μ := (volume : Measure TransverseCell))
    (fun u => β (transverseFastPoint x u)) (M • transversePoint x)).trans (hMean x)

theorem translatedFastProfile_winding (M N : ℕ) (β : TransverseFastCell → ℝ)
    (x : Cell) :
    translatedFastProfile M β (transverseFastPoint x (N • transversePoint x)) =
      β (transverseFastPoint x ((N+M) • transversePoint x)) := by
  change β (transverseFastPoint x (N • transversePoint x+M • transversePoint x)) = _
  rw [add_nsmul]

theorem translatedFastProfile_woundField
    (M N : ℕ) (A : Field) (β : TransverseFastCell → ℝ) :
    woundAxialField A (translatedFastProfile M β) N = woundAxialField A β (N+M) := by
  funext x i j
  simp only [woundAxialField,translatedFastProfile_winding]

/-- Passing to a tail by fast translation leaves eventual omission of
the original winding family unchanged. -/
theorem eventually_noFlatOn_wound_of_translatedFastProfile
    (M : ℕ) (A : Field) (β : TransverseFastCell → ℝ)
    (h : ∀ᶠ N : ℕ in atTop, NoFlatOn (woundAxialField A (translatedFastProfile M β) N) univ) :
    ∀ᶠ N : ℕ in atTop, NoFlatOn (woundAxialField A β N) univ := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (K+M)] with N hN
  have hh := hK (N-M) (by omega)
  rw [translatedFastProfile_woundField,show N-M+M = N by omega] at hh
  exact hh

end PeriodicAcoustic.Class42
