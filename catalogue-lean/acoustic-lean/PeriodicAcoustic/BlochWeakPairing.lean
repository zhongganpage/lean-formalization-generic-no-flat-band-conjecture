import PeriodicAcoustic.BlochMultipliers
import PeriodicAcoustic.BlochClosedForm

/-! Direct integral formula for the weak form of the periodically lifted
tensor and its mass pairing. -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

abbrev PeriodicBlochFormData := BlochFormIndex → BlochPhaseL2 CellL2

/-- Apply the periodic Bloch transform to every coordinate of a graph tuple. -/
def blochFormData (F : WholeSpaceFormData) : PeriodicBlochFormData :=
  fun j => periodicWholeSpaceBlochEquiv (F j)

/-- The fibrewise shifted form written on value and momentum coordinates. -/
def coordinateWeakPairing (A : Field) (hA : BoundedField A) (E : ℝ)
    (G F : BlochFormIndex → CellL2) : ℂ :=
  (∑ i, ∑ j, inner ℂ (G (some i)) (fieldEntryCLM A hA i j (F (some j)))) -
    (E : ℂ) * inner ℂ (G none) (F none)

/-- The weak form of the Euclidean periodic lift, minus its spectral mass term. -/
def wholeSpaceWeakPairing (A : Field) (hA : BoundedField A) (E : ℝ)
    (G F : WholeSpaceFormData) : ℂ :=
  (∑ i, ∑ j, inner ℂ (G (some i)) (wholeSpaceFieldEntry A hA i j (F (some j)))) -
    (E : ℂ) * inner ℂ (G none) (F none)

private theorem integrable_phase_term (A : Field) (hA : BoundedField A)
    (G F : PeriodicBlochFormData) (i j : Fin 3) :
    Integrable (fun q : Cell => inner ℂ (G (some i) q) (fieldEntryCLM A hA i j (F (some j) q))) volume := by
  let T := fieldEntryCLM A hA i j
  refine (L2.integrable_inner (𝕜 := ℂ) (G (some i)) (T.compLp (F (some j)))).congr ?_
  filter_upwards [T.coeFn_compLp (F (some j))] with q hq
  exact congrArg (inner ℂ (G (some i) q)) hq

theorem integrable_coordinateWeakPairing (A : Field) (hA : BoundedField A) (E : ℝ)
    (G F : PeriodicBlochFormData) :
    Integrable (fun q : Cell => coordinateWeakPairing A hA E (fun i => G i q) (fun i => F i q)) volume :=
  (integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
    integrable_phase_term A hA G F i j))).sub
      ((L2.integrable_inner (𝕜 := ℂ) (G none) (F none)).const_mul (E : ℂ))

/-- Plancherel takes the shifted Euclidean form to the integral of the
same shifted coefficient form on periodic Bloch coordinates. -/
theorem wholeSpaceWeakPairing_eq_integral (A : Field) (hA : BoundedField A) (E : ℝ)
    (G F : WholeSpaceFormData) : wholeSpaceWeakPairing A hA E G F =
      ∫ q : Cell, coordinateWeakPairing A hA E
        (fun i => blochFormData G i q) (fun i => blochFormData F i q) := by
  let U := periodicWholeSpaceBlochEquiv
  have hterm (i j : Fin 3) :
      inner ℂ (G (some i)) (wholeSpaceFieldEntry A hA i j (F (some j))) =
        ∫ q : Cell, inner ℂ (U (G (some i)) q) (fieldEntryCLM A hA i j (U (F (some j)) q)) := by
    rw [← U.inner_map_map, periodicWholeSpaceBlochEquiv_fieldEntry, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(fieldEntryCLM A hA i j).coeFn_compLp (U (F (some j)))] with q hq
    exact congrArg (inner ℂ (U (G (some i)) q)) hq
  have hmass : inner ℂ (G none) (F none) = ∫ q : Cell, inner ℂ (U (G none) q) (U (F none) q) := by
    rw [← U.inner_map_map, L2.inner_def]
  let f (i j : Fin 3) (q : Cell) := inner ℂ (U (G (some i)) q) (fieldEntryCLM A hA i j (U (F (some j)) q))
  let m (q : Cell) := inner ℂ (U (G none) q) (U (F none) q)
  have hf (i j : Fin 3) : Integrable (f i j) volume :=
    integrable_phase_term A hA (blochFormData G) (blochFormData F) i j
  have hi (i : Fin 3) : Integrable (fun q => ∑ j, f i j q) volume := integrable_finsetSum _ (fun j _ => hf i j)
  have hm : Integrable m volume := L2.integrable_inner (U (G none)) (U (F none))
  change _ = ∫ q : Cell, (∑ i, ∑ j, f i j q) - (E : ℂ) * m q
  calc
    _ = (∑ i, ∑ j, ∫ q : Cell, f i j q) - (E : ℂ) * ∫ q : Cell, m q := by
      simp only [wholeSpaceWeakPairing, hterm, hmass, f, m]
    _ = (∫ q : Cell, ∑ i, ∑ j, f i j q) - (E : ℂ) * ∫ q : Cell, m q := by
      rw [integral_finsetSum Finset.univ (fun i _ => hi i)]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      exact (integral_finsetSum Finset.univ (fun j _ => hf i j)).symm
    _ = _ := by
      rw [integral_sub (integrable_finsetSum Finset.univ (fun i _ => hi i)) (hm.const_mul (E : ℂ)),
        integral_const_mul]

/-- All four coordinates of a transformed element of the Euclidean form
domain belong to the established weak fibre graph at almost every phase. -/
theorem blochFormData_ae_fibreGraph (F : WholeSpaceFormData) (hF : F ∈ wholeSpaceClosedForm) :
    ∀ᵐ q : Cell ∂volume, ∃ u : formGraph (blochPhaseLift q),
      blochFormData F none q = formGraphValue _ u ∧
      ∀ j, blochFormData F (some j) q = formGraphGrad _ j u := by
  filter_upwards [wholeSpaceClosedForm_ae_fibreGraph F hF,
    ae_all_iff.mpr (fun j => periodicWholeSpaceBlochEquiv_ae (F j))] with q hgraph hU
  obtain ⟨u, hu⟩ := hgraph
  refine ⟨u, periodicCellRestriction.injective ?_, fun j => periodicCellRestriction.injective ?_⟩
  · exact (hU none).trans (congrFun hu none)
  · exact (hU (some j)).trans (congrFun hu (some j))

/-- On graph vectors the coordinate formula is exactly the original weak
fibre pairing used by `Present` and `Omitted`. -/
theorem coordinateWeakPairing_eq_weakForm (A : Field) (hA : BoundedField A) (E : ℝ)
    {k : Phase} (v u : formGraph k) :
    coordinateWeakPairing A hA E (fun j => j.elim (formGraphValue k v) (fun i => formGraphGrad k i v))
      (fun j => j.elim (formGraphValue k u) (fun i => formGraphGrad k i u)) =
    weakForm A (formGraphEquiv k v) (formGraphEquiv k u) -
      (E : ℂ) * inner ℂ (formGraphValue k v) (formGraphValue k u) := by
  rw [weakForm_eq_fieldEntryCLM A hA]
  rfl

end PeriodicAcoustic
