import PeriodicAcoustic.CoordinateReflection
import PeriodicAcoustic.Class42WoundTranslation
import PeriodicAcoustic.FlatEigenEquivalence

/-! Reduction from reflection about a translated hyperplane to
Friedlander's centered whole-space theorem for smooth coefficients. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped InnerProductSpace ContDiff

namespace PeriodicAcoustic.Class03

open Class42

attribute [local instance] circleHaarMeasureSpace
local instance : (volume : Measure UnitAddCircle).IsAddHaarMeasure :=
  inferInstanceAs AddCircle.haarAddCircle.IsAddHaarMeasure

def translatedField (A : Field) (y : Cell) : Field := fun x => A (x+y)

theorem bounded_translatedField (A : Field) (hA : BoundedField A) (y : Cell) :
    BoundedField (translatedField A y) := by
  let h := (measurePreserving_add_right (volume : Measure Cell) y).quasiMeasurePreserving
  obtain ⟨b, hb⟩ := hA.bound
  exact ⟨fun i j => (hA.measurable i j).comp_quasiMeasurePreserving h,
    ⟨b, fun i j => h.ae (hb i j)⟩⟩

private theorem present_translate {A : Field} {k : Phase} {E : ℝ}
    (y : Cell) (h : Present A k E) : Present (translatedField A y) k E := by
  obtain ⟨u, hu, hw⟩ := h
  refine ⟨cellTranslateForm y u, ?_, ?_⟩
  · exact fun hzero => hu ((cellTranslation y).injective (hzero.trans (map_zero _).symm))
  · intro v
    obtain ⟨w, rfl⟩ : ∃ w, cellTranslateForm y w = v :=
      ⟨cellTranslateForm (-y) v, cellTranslateForm_neg_apply y v⟩
    change weakForm (fun x => A (x+y)) (cellTranslateForm y w) (cellTranslateForm y u) = _
    rw [weakForm_cellTranslate, hw,
      show inner ℂ (cellTranslateForm y w).val (cellTranslateForm y u).val =
        inner ℂ w.val u.val from (cellTranslation y).inner_map_map _ _]

theorem present_translatedField_iff (A : Field) (y : Cell) (k : Phase) (E : ℝ) :
    Present (translatedField A y) k E ↔ Present A k E := by
  constructor
  · intro h
    have he : translatedField (translatedField A y) (-y) = A := by
      funext x
      simp only [translatedField, add_assoc, neg_add_cancel, add_zero]
    exact he ▸ present_translate (-y) h
  · exact present_translate y

theorem centered_reflection_of_translated_hyperplane (A : Field) (j : Fin 3) (y : Cell)
    (hR : ∀ x i l, A (coordinateReflection j (x-y)+y) i l =
      reflectionSign j i * A x i l * reflectionSign j l) :
    ReflectionInvariant j (translatedField A y) := by
  intro x i l
  simpa [translatedField] using hR (x+y) i l

theorem smooth_translatedField (A : Field) (c : Phase)
    (hA : ∀ i l, ContDiff ℝ ∞ (fun x => A (torusProjection x) i l)) (i l : Fin 3) :
    ContDiff ℝ ∞ (fun x => translatedField A (torusProjection c) (torusProjection x) i l) := by
  have heq (x : Phase) : torusProjection (x+c) = torusProjection x + torusProjection c := by
    funext j
    exact AddCircle.coe_add 1 (x j) (c j)
  have h := (hA i l).comp
    (contDiff_id.add contDiff_const : ContDiff ℝ ∞ (fun x : Phase => x+c))
  change ContDiff ℝ ∞ (fun x => A (torusProjection (x+c)) i l) at h
  simpa only [heq, translatedField] using h

theorem bounded_of_smooth_field (A : Field)
    (hA : ∀ i l, ContDiff ℝ ∞ (fun x => A (torusProjection x) i l)) :
    BoundedField A := by
  have hc (i l : Fin 3) : Continuous (fun x => A x i l) :=
    torusProjection_quotient.continuous_iff.mpr (hA i l).continuous
  let f (i l : Fin 3) : C(Cell, ℝ) := ⟨_, hc i l⟩
  refine ⟨fun i l => (hc i l).aestronglyMeasurable, ⟨∑ i, ∑ l, ‖f i l‖, ?_⟩⟩
  intro i l
  filter_upwards [] with x
  have hi : ‖f i l‖ ≤ ∑ t, ‖f i t‖ :=
    Finset.single_le_sum (fun t _ => norm_nonneg (f i t)) (Finset.mem_univ l)
  have hl : (∑ t, ‖f i t‖) ≤ ∑ q, ∑ t, ‖f q t‖ :=
    Finset.single_le_sum (fun q _ => Finset.sum_nonneg fun t _ => norm_nonneg (f q t))
      (Finset.mem_univ i)
  exact ((f i l).norm_coe_le_norm x).trans (hi.trans hl)

/-- The no-point-spectrum consequence of Friedlander's reflection theorem,
at period one and zero first- and zeroth-order terms. The statement uses
the same Euclidean weak-operator graph as the verified Bloch equivalence.
The original theorem is in Commun. Math. Phys. 229 (2002), 49–55. -/
def FriedlanderReflectionTheorem : Prop :=
  ∀ (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a), (∀ x i l, A x i l = A x l i) →
    (∀ i l, ContDiff ℝ ∞ (fun x => A (torusProjection x) i l)) →
    (∃ j : Fin 3, ReflectionInvariant j A) →
    ∀ E : ℝ, ¬ ∃ u : WholeSpaceL2, u ≠ 0 ∧
      (u, (E : ℂ) • u) ∈ (wholeSpaceOperator A hA a ha hell).graph

/-- Every smooth symmetric uniformly elliptic field invariant under any
translated coordinate reflection has no flat energy, given the cited
whole-space reflection theorem. No transverse commutation is needed. -/
theorem noFlat_of_reflection_hyperplane (friedlander : FriedlanderReflectionTheorem)
    (A : Field) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) (hS : ∀ x i l, A x i l = A x l i)
    (hSmooth : ∀ i l, ContDiff ℝ ∞ (fun x => A (torusProjection x) i l))
    (j : Fin 3) (c : Phase)
    (hR : ∀ x i l, A (coordinateReflection j (x-torusProjection c)+torusProjection c) i l =
      reflectionSign j i * A x i l * reflectionSign j l) :
    NoFlatOn A Set.univ := by
  let y := torusProjection c
  let B := translatedField A y
  have hb := bounded_translatedField A (bounded_of_smooth_field A hSmooth) y
  have hellB : RealElliptic B a := fun x v => hell (x+y) v
  have hr : ReflectionInvariant j B := centered_reflection_of_translated_hyperplane A j y hR
  have hmiss : NoFlatOn B Set.univ :=
    (noFlatOn_iff_wholeSpaceOperator_noEigenvalue B hb a ha hellB Set.univ).mpr
      (fun E _ => friedlander B hb a ha hellB
        (fun x i l => hS (x+y) i l) (smooth_translatedField A c hSmooth) ⟨j, hr⟩ E)
  intro E hE
  obtain ⟨k, hk⟩ := hmiss E hE
  exact ⟨k, fun h => hk ((present_translatedField_iff A y k E).mpr h)⟩

end PeriodicAcoustic.Class03
