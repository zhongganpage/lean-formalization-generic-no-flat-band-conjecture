import PeriodicAcoustic.Class43FastTransverseApproximation
import PeriodicAcoustic.Class39OpticalDerivativeBounds

/-! A jointly smooth profile on the slow torus and the two independent
fast circles has a single axial derivative budget for all windings. -/

noncomputable section

open Function Set Topology UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class43

open Class39

/-- The real lift uses the same fast and slow coordinates as `transverseFastPoint`. -/
def transverseFastProjection (y : (Fin 2 ⊕ Fin 3) → ℝ) : TransverseFastCell :=
  fun i => (y i : UnitAddCircle)

theorem transverseFastProjection_quotient : IsQuotientMap transverseFastProjection := by
  have h : ∀ _ : Fin 2 ⊕ Fin 3, IsOpenQuotientMap (fun x : ℝ => (x : UnitAddCircle)) :=
    fun _ => QuotientAddGroup.isOpenQuotientMap_mk
  exact (IsOpenQuotientMap.piMap h).isQuotientMap

/-- Differentiate in the slow axial coordinate with both fast variables fixed. -/
def transverseFastAxialDerivative (f : TransverseFastCell → ℝ) (y : TransverseFastCell) : ℝ :=
  deriv (fun t : ℝ => f (y + Pi.single (Sum.inr 0) (t : UnitAddCircle))) 0

private theorem transverseFastProjection_axialTranslate (y : (Fin 2 ⊕ Fin 3) → ℝ) (t : ℝ) :
    transverseFastProjection (y + t • Pi.single (Sum.inr 0) (1 : ℝ)) =
      transverseFastProjection y + Pi.single (Sum.inr 0) (t : UnitAddCircle) := by
  funext i
  change ((y i + t * (Pi.single (Sum.inr 0) 1 : (Fin 2 ⊕ Fin 3) → ℝ) i : ℝ) : UnitAddCircle) =
    (y i : UnitAddCircle) + _
  rw [AddCircle.coe_add]
  by_cases h : i = Sum.inr 0
  · subst i
    simp
  · simp [Pi.single_eq_of_ne h]

theorem transverseFastAxialDerivative_lift {f : TransverseFastCell → ℝ}
    (hf : ContDiff ℝ ∞ (f ∘ transverseFastProjection)) (y : (Fin 2 ⊕ Fin 3) → ℝ) :
    transverseFastAxialDerivative f (transverseFastProjection y) =
      fderiv ℝ (f ∘ transverseFastProjection) y (Pi.single (Sum.inr 0) 1) := by
  let e : (Fin 2 ⊕ Fin 3) → ℝ := Pi.single (Sum.inr 0) 1
  have hline : HasDerivAt (fun t : ℝ => y + t • e) e 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add y
  have hd := (hf.differentiable (by simp) (y + (0 : ℝ) • e)).hasFDerivAt.comp_hasDerivAt 0 hline
  simpa only [e, transverseFastAxialDerivative, Function.comp_def, zero_smul, add_zero,
    transverseFastProjection_axialTranslate] using hd.deriv

theorem transverseFastAxialDerivative_smooth {f : TransverseFastCell → ℝ}
    (hf : ContDiff ℝ ∞ (f ∘ transverseFastProjection)) :
    ContDiff ℝ ∞ (transverseFastAxialDerivative f ∘ transverseFastProjection) := by
  have he : transverseFastAxialDerivative f ∘ transverseFastProjection =
      (fun y => fderiv ℝ (f ∘ transverseFastProjection) y (Pi.single (Sum.inr 0) 1)) :=
    funext (transverseFastAxialDerivative_lift hf)
  rw [he]
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem transverseFastAxialDerivative_iterate_smooth {f : TransverseFastCell → ℝ}
    (hf : ContDiff ℝ ∞ (f ∘ transverseFastProjection)) (k : ℕ) :
    ContDiff ℝ ∞ ((transverseFastAxialDerivative^[k] f) ∘ transverseFastProjection) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact transverseFastAxialDerivative_smooth ih

private theorem transverseFastPoint_axialTranslate (x : Cell) (u : TransverseCell) (t : ℝ) :
    transverseFastPoint (x + coordinateShift 0 t) u =
      transverseFastPoint x u + Pi.single (Sum.inr 0) (t : UnitAddCircle) := by
  funext i
  cases i with
  | inl j => simp [transverseFastPoint]
  | inr j => by_cases h : j = 0 <;> simp [transverseFastPoint, coordinateShift, h]

theorem realCoordinateDeriv_transverseFastSlice (f : TransverseFastCell → ℝ) (u : TransverseCell) :
    realCoordinateDeriv 0 (fun x => f (transverseFastPoint x u)) =
      fun x => transverseFastAxialDerivative f (transverseFastPoint x u) := by
  funext x
  simp only [realCoordinateDeriv, transverseFastAxialDerivative, transverseFastPoint_axialTranslate]

theorem realCoordinateDeriv_transverseFastWinding (f : TransverseFastCell → ℝ) (N : ℕ) :
    realCoordinateDeriv 0 (fun x : Cell => f (transverseFastPoint x (N • transversePoint x))) =
      fun x : Cell => transverseFastAxialDerivative f (transverseFastPoint x (N • transversePoint x)) := by
  funext x
  have he (t : ℝ) : transversePoint (x + coordinateShift 0 t) = transversePoint x := by
    funext j
    simp [transversePoint, coordinateShift]
  simp only [realCoordinateDeriv, transverseFastAxialDerivative, he, transverseFastPoint_axialTranslate]

private theorem realCoordinateDeriv_iterate_transverseFastWinding (f : TransverseFastCell → ℝ) (N k : ℕ) :
    (realCoordinateDeriv 0)^[k] (fun x : Cell => f (transverseFastPoint x (N • transversePoint x))) =
      fun x : Cell => (transverseFastAxialDerivative^[k] f) (transverseFastPoint x (N • transversePoint x)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, realCoordinateDeriv_transverseFastWinding]
    simp only [Function.iterate_succ_apply']

theorem transverseFastSlice_smooth {f : TransverseFastCell → ℝ}
    (hf : ContDiff ℝ ∞ (f ∘ transverseFastProjection)) (u : TransverseCell) :
    SmoothPeriodicScalar (fun x => (f (transverseFastPoint x u) : ℂ)) := by
  have hLift (j : Fin 2) : ∃ U : ℝ, (U : UnitAddCircle) = u j :=
    QuotientAddGroup.mk_surjective (u j)
  choose U hU using hLift
  let P (y : Phase) : (Fin 2 ⊕ Fin 3) → ℝ := Sum.elim U y
  have hP : ContDiff ℝ ∞ P := by
    apply contDiff_pi.mpr
    intro i
    cases i with
    | inl j => exact contDiff_const
    | inr j => exact contDiff_apply ℝ ℝ j
  have he (y : Phase) : transverseFastPoint (torusProjection y) u =
      transverseFastProjection (P y) := by
    funext i
    cases i with
    | inl j => exact (hU j).symm
    | inr j => rfl
  change ContDiff ℝ ∞ (fun y : Phase => (f (transverseFastPoint (torusProjection y) u) : ℂ))
  simp_rw [he]
  exact Complex.ofRealCLM.contDiff.comp (hf.comp hP)

theorem transverseFastWinding_smooth {f : TransverseFastCell → ℝ}
    (hf : ContDiff ℝ ∞ (f ∘ transverseFastProjection)) (N : ℕ) :
    SmoothPeriodicScalar (fun x : Cell => (f (transverseFastPoint x (N • transversePoint x)) : ℂ)) := by
  let P (y : Phase) : (Fin 2 ⊕ Fin 3) → ℝ := Sum.elim (fun j => (N : ℝ) * y j.succ) y
  have hP : ContDiff ℝ ∞ P := by
    apply contDiff_pi.mpr
    intro i
    cases i with
    | inl j => exact contDiff_const.mul (contDiff_apply ℝ ℝ j.succ)
    | inr j => exact contDiff_apply ℝ ℝ j
  have he (y : Phase) : transverseFastPoint (torusProjection y) (N • transversePoint (torusProjection y)) =
      transverseFastProjection (P y) := by
    funext i
    cases i with
    | inl j =>
      change N • (y j.succ : UnitAddCircle) = (((N : ℝ) * y j.succ : ℝ) : UnitAddCircle)
      rw [← nsmul_eq_mul, AddCircle.coe_nsmul]
    | inr j => rfl
  change ContDiff ℝ ∞ (fun y : Phase =>
    (f (transverseFastPoint (torusProjection y) (N • transversePoint (torusProjection y))) : ℂ))
  simp_rw [he]
  exact Complex.ofRealCLM.contDiff.comp (hf.comp hP)

/-- One bound works for every normalized axial derivative up to the chosen
order and for every winding degree. -/
theorem exists_transverseFastAxialDerivativesBounded {f : TransverseFastCell → ℝ}
    (hf : ContDiff ℝ ∞ (f ∘ transverseFastProjection)) (k : ℕ) :
    ∃ B ≥ 0, (∀ j ≤ k, ∀ y, |(transverseFastAxialDerivative^[j] f) y| ≤ B) ∧
      (∀ N : ℕ, AxialDerivativesBounded k B (fun x => f (transverseFastPoint x (N • transversePoint x)))) := by
  have hbound : ∃ B ≥ 0, ∀ j ≤ k, ∀ y, |(transverseFastAxialDerivative^[j] f) y| ≤ B := by
    have hb (j : ℕ) : ∃ B > 0, ∀ y, |(transverseFastAxialDerivative^[j] f) y| ≤ B := by
      have hc := transverseFastProjection_quotient.continuous_iff.mpr
        (transverseFastAxialDerivative_iterate_smooth hf j).continuous
      obtain ⟨B, hB, h⟩ := (isCompact_univ.image hc).isBounded.exists_pos_norm_le
      exact ⟨B, hB, fun y => by
        simpa only [Real.norm_eq_abs] using h _ (mem_image_of_mem _ (mem_univ y))⟩
    induction k with
    | zero =>
      obtain ⟨B, hB, h⟩ := hb 0
      exact ⟨B, hB.le, fun j hj y => Nat.eq_zero_of_le_zero hj ▸ h y⟩
    | succ k ih =>
      obtain ⟨A, hA, h⟩ := ih
      obtain ⟨B, _, h'⟩ := hb (k + 1)
      refine ⟨max A B, hA.trans (le_max_left _ _), fun j hj y => ?_⟩
      rcases lt_or_eq_of_le hj with hlt | rfl
      · exact (h j (Nat.le_of_lt_succ hlt) y).trans (le_max_left _ _)
      · exact (h' y).trans (le_max_right _ _)
  obtain ⟨B, hB, h⟩ := hbound
  refine ⟨B, hB, h, fun N j hj x => ?_⟩
  rw [realCoordinateDeriv_iterate_transverseFastWinding]
  exact h j hj _

end PeriodicAcoustic.Class43

