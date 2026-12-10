import PeriodicAcoustic.Class41FastWindingApproximation
import PeriodicAcoustic.Class39OpticalDerivativeBounds

/-! Axial regularity and compactness for a jointly smooth profile in the
three slow coordinates and one independent fast coordinate. -/

noncomputable section

open Function Set Topology UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class41

open Class39

/-- The real lift places the fast variable first. -/
def fastTorusProjection (y : Fin 4 → ℝ) : UnitAddTorus (Fin 4) :=
  fun i => (y i : UnitAddCircle)

theorem fastTorusProjection_quotient : IsQuotientMap fastTorusProjection := by
  have h : ∀ _ : Fin 4, IsOpenQuotientMap (fun x : ℝ => (x : UnitAddCircle)) :=
    fun _ => QuotientAddGroup.isOpenQuotientMap_mk
  exact (IsOpenQuotientMap.piMap h).isQuotientMap

/-- Differentiate in the slow axial coordinate, leaving the fast circle fixed. -/
def fastAxialDerivative (f : UnitAddTorus (Fin 4) → ℝ) (y : UnitAddTorus (Fin 4)) : ℝ :=
  deriv (fun t : ℝ => f (y + Pi.single 1 (t : UnitAddCircle))) 0

private theorem fastTorusProjection_axialTranslate (y : Fin 4 → ℝ) (t : ℝ) :
    fastTorusProjection (y + t • Pi.single 1 (1 : ℝ)) =
      fastTorusProjection y + Pi.single 1 (t : UnitAddCircle) := by
  funext i
  change ((y i + t * (Pi.single 1 1 : Fin 4 → ℝ) i : ℝ) : UnitAddCircle) = (y i : UnitAddCircle) + _
  rw [AddCircle.coe_add]
  by_cases h : i = 1
  · subst i
    simp
  · simp [Pi.single_eq_of_ne h]

theorem fastAxialDerivative_lift {f : UnitAddTorus (Fin 4) → ℝ}
    (hf : ContDiff ℝ ∞ (f ∘ fastTorusProjection)) (y : Fin 4 → ℝ) :
    fastAxialDerivative f (fastTorusProjection y) =
      fderiv ℝ (f ∘ fastTorusProjection) y (Pi.single 1 1) := by
  let e : Fin 4 → ℝ := Pi.single 1 1
  have hline : HasDerivAt (fun t : ℝ => y + t • e) e 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add y
  have hd := (hf.differentiable (by simp) (y + (0 : ℝ) • e)).hasFDerivAt.comp_hasDerivAt 0 hline
  simpa only [e, fastAxialDerivative, Function.comp_def, zero_smul, add_zero,
    fastTorusProjection_axialTranslate] using hd.deriv

theorem fastAxialDerivative_smooth {f : UnitAddTorus (Fin 4) → ℝ}
    (hf : ContDiff ℝ ∞ (f ∘ fastTorusProjection)) :
    ContDiff ℝ ∞ (fastAxialDerivative f ∘ fastTorusProjection) := by
  have he : fastAxialDerivative f ∘ fastTorusProjection =
      (fun y => fderiv ℝ (f ∘ fastTorusProjection) y (Pi.single 1 1)) :=
    funext (fastAxialDerivative_lift hf)
  rw [he]
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem fastAxialDerivative_iterate_smooth {f : UnitAddTorus (Fin 4) → ℝ}
    (hf : ContDiff ℝ ∞ (f ∘ fastTorusProjection)) (k : ℕ) :
    ContDiff ℝ ∞ ((fastAxialDerivative^[k] f) ∘ fastTorusProjection) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact fastAxialDerivative_smooth ih

theorem fastAxialDerivative_iterate_continuous {f : UnitAddTorus (Fin 4) → ℝ}
    (hf : ContDiff ℝ ∞ (f ∘ fastTorusProjection)) (k : ℕ) :
    Continuous (fastAxialDerivative^[k] f) :=
  fastTorusProjection_quotient.continuous_iff.mpr (fastAxialDerivative_iterate_smooth hf k).continuous

private theorem fastCirclePoint_axialTranslate (x : Cell) (u : UnitAddCircle) (t : ℝ) :
    fastCirclePoint (x + coordinateShift 0 t) u =
      fastCirclePoint x u + Pi.single 1 (t : UnitAddCircle) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [fastCirclePoint]
  · change (x + coordinateShift 0 t) j =
      x j + (Pi.single 1 (t : UnitAddCircle) : UnitAddTorus (Fin 4)) j.succ
    fin_cases j <;> simp [coordinateShift]

theorem realCoordinateDeriv_fastCircleSlice (f : UnitAddTorus (Fin 4) → ℝ) (u : UnitAddCircle) :
    realCoordinateDeriv 0 (fun x => f (fastCirclePoint x u)) =
      fun x => fastAxialDerivative f (fastCirclePoint x u) := by
  funext x
  simp only [realCoordinateDeriv, fastAxialDerivative, fastCirclePoint_axialTranslate]

theorem realCoordinateDeriv_fastWinding (f : UnitAddTorus (Fin 4) → ℝ) (N : ℕ) :
    realCoordinateDeriv 0 (fun x : Cell => f (fastCirclePoint x (N • x 1))) =
      fun x : Cell => fastAxialDerivative f (fastCirclePoint x (N • x 1)) := by
  funext x
  have he (t : ℝ) : (x + coordinateShift 0 t) 1 = x 1 := by
    simp [coordinateShift]
  simp only [realCoordinateDeriv, fastAxialDerivative, he, fastCirclePoint_axialTranslate]

theorem realCoordinateDeriv_iterate_fastCircleSlice (f : UnitAddTorus (Fin 4) → ℝ)
    (u : UnitAddCircle) (k : ℕ) :
    (realCoordinateDeriv 0)^[k] (fun x => f (fastCirclePoint x u)) =
      fun x => (fastAxialDerivative^[k] f) (fastCirclePoint x u) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, realCoordinateDeriv_fastCircleSlice]
    simp only [Function.iterate_succ_apply']

theorem realCoordinateDeriv_iterate_fastWinding (f : UnitAddTorus (Fin 4) → ℝ) (N k : ℕ) :
    (realCoordinateDeriv 0)^[k] (fun x : Cell => f (fastCirclePoint x (N • x 1))) =
      fun x : Cell => (fastAxialDerivative^[k] f) (fastCirclePoint x (N • x 1)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, realCoordinateDeriv_fastWinding]
    simp only [Function.iterate_succ_apply']

theorem fastCircleSlice_smooth {f : UnitAddTorus (Fin 4) → ℝ}
    (hf : ContDiff ℝ ∞ (f ∘ fastTorusProjection)) (u : UnitAddCircle) :
    SmoothPeriodicScalar (fun x => (f (fastCirclePoint x u) : ℂ)) := by
  obtain ⟨U, rfl⟩ := QuotientAddGroup.mk_surjective u
  let P (y : Phase) : Fin 4 → ℝ := Fin.cases U y
  have hP : ContDiff ℝ ∞ P := by
    apply contDiff_pi.mpr
    intro i
    exact Fin.cases contDiff_const (fun j => contDiff_apply ℝ ℝ j) i
  have he (y : Phase) : fastCirclePoint (torusProjection y) (U : UnitAddCircle) =
      fastTorusProjection (P y) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  change ContDiff ℝ ∞ (fun y : Phase => (f (fastCirclePoint (torusProjection y) (U : UnitAddCircle)) : ℂ))
  simp_rw [he]
  exact Complex.ofRealCLM.contDiff.comp (hf.comp hP)

theorem fastWinding_smooth {f : UnitAddTorus (Fin 4) → ℝ}
    (hf : ContDiff ℝ ∞ (f ∘ fastTorusProjection)) (N : ℕ) :
    SmoothPeriodicScalar (fun x : Cell => (f (fastCirclePoint x (N • x 1)) : ℂ)) := by
  let P (y : Phase) : Fin 4 → ℝ := Fin.cases ((N : ℝ) * y 1) y
  have hP : ContDiff ℝ ∞ P := by
    apply contDiff_pi.mpr
    intro i
    exact Fin.cases (contDiff_const.mul (contDiff_apply ℝ ℝ 1))
      (fun j => contDiff_apply ℝ ℝ j) i
  have he (y : Phase) : fastCirclePoint (torusProjection y) (N • torusProjection y 1) =
      fastTorusProjection (P y) := by
    funext i
    refine Fin.cases ?_ (fun _ => rfl) i
    change N • (y 1 : UnitAddCircle) = (((N : ℝ) * y 1 : ℝ) : UnitAddCircle)
    rw [← nsmul_eq_mul, AddCircle.coe_nsmul]
  change ContDiff ℝ ∞ (fun y : Phase => (f (fastCirclePoint (torusProjection y) (N • torusProjection y 1)) : ℂ))
  simp_rw [he]
  exact Complex.ofRealCLM.contDiff.comp (hf.comp hP)

/-- A finite number of jointly smooth axial derivatives are uniformly bounded
at once on the compact four-torus. The same bound applies to all fixed fast
slices and to every winding because the winding leaves the axial variable fixed. -/
theorem exists_fastAxialDerivativesBounded {f : UnitAddTorus (Fin 4) → ℝ}
    (hf : ContDiff ℝ ∞ (f ∘ fastTorusProjection)) (k : ℕ) :
    ∃ B ≥ 0,
      (∀ u, AxialDerivativesBounded k B (fun x => f (fastCirclePoint x u))) ∧
      (∀ N : ℕ, AxialDerivativesBounded k B (fun x => f (fastCirclePoint x (N • x 1)))) := by
  have hbound : ∃ B ≥ 0, ∀ j ≤ k, ∀ y, |(fastAxialDerivative^[j] f) y| ≤ B := by
    have hb (j : ℕ) : ∃ B > 0, ∀ y, |(fastAxialDerivative^[j] f) y| ≤ B := by
      obtain ⟨B, hB, h⟩ := (isCompact_univ.image
        (fastAxialDerivative_iterate_continuous hf j)).isBounded.exists_pos_norm_le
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
  refine ⟨B, hB, fun u j hj x => ?_, fun N j hj x => ?_⟩
  · rw [realCoordinateDeriv_iterate_fastCircleSlice]
    exact h j hj _
  · rw [realCoordinateDeriv_iterate_fastWinding]
    exact h j hj _

end PeriodicAcoustic.Class41
