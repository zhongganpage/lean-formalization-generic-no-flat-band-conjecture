import PeriodicAcoustic.HalfCellVarianceTensorization
import PeriodicAcoustic.FourierDomain

/-! The two-observation weighted cut on the physical unit cube. The axial
coordinate is split into halves, and each transverse coordinate is left whole. -/

noncomputable section

open Function MeasureTheory Set
open scoped ENNReal

namespace PeriodicAcoustic

def halfCellLowerEdge (j : Fin 2) (i : Fin 3) : ℝ :=
  if i = 0 then (j.val : ℝ)/2 else 0

def halfCellUpperEdge (j : Fin 2) (i : Fin 3) : ℝ :=
  if i = 0 then ((j.val : ℝ)+1)/2 else 1

theorem halfCellLowerEdge_lt_upper (j : Fin 2) (i : Fin 3) :
    halfCellLowerEdge j i < halfCellUpperEdge j i := by
  by_cases h : i = 0
  · simp only [halfCellLowerEdge,halfCellUpperEdge,h,↓reduceIte]
    linarith
  · simp [halfCellLowerEdge,halfCellUpperEdge,h]

def halfCellProbability (j : Fin 2) : Measure Phase :=
  Measure.pi fun i => intervalProbability (halfCellLowerEdge j i) (halfCellUpperEdge j i)

instance (j : Fin 2) : IsProbabilityMeasure (halfCellProbability j) := by
  let _ (i : Fin 3) := intervalProbability_isProbability (halfCellLowerEdge_lt_upper j i)
  unfold halfCellProbability
  infer_instance

def wholeCellProbability : Measure Phase :=
  Measure.pi fun _ => intervalProbability 0 1

instance : IsProbabilityMeasure wholeCellProbability := by
  let _ := intervalProbability_isProbability (a := (0 : ℝ)) (b := 1) zero_lt_one
  unfold wholeCellProbability
  infer_instance

theorem wholeCellProbability_eq_restrict :
    wholeCellProbability =
      (volume : Measure Phase).restrict {x | ∀ i, x i ∈ Ioc (0 : ℝ) 1} := by
  have h : intervalProbability 0 1 = (volume : Measure ℝ).restrict (Ioc 0 1) := by
    simp [intervalProbability]
  simp only [wholeCellProbability,h,volume_pi]
  rw [← Measure.restrict_pi_pi]
  congr 1
  exact Set.ext (fun _ => Set.mem_univ_pi)

/-- A normalized half-cell has density two on that half. -/
theorem halfCellProbability_add :
    halfCellProbability 0 + halfCellProbability 1 = (2 : ℝ≥0∞) • wholeCellProbability := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  let ν : Measure (Fin 2 → ℝ) := Measure.pi fun _ => intervalProbability 0 1
  let _ (i : Fin 3) := intervalProbability_isProbability (halfCellLowerEdge_lt_upper 0 i)
  let _ (i : Fin 3) := intervalProbability_isProbability (halfCellLowerEdge_lt_upper 1 i)
  let _ := intervalProbability_isProbability (a := (0 : ℝ)) (b := 1) zero_lt_one
  let _ := intervalProbability_isProbability (a := (0 : ℝ)) (b := 1/2) (by norm_num)
  let _ := intervalProbability_isProbability (a := (1/2 : ℝ)) (b := 1) (by norm_num)
  have h0 : Measure.map e (halfCellProbability 0) =
      (intervalProbability 0 (1/2)).prod ν := by
    have h := (measurePreserving_piFinSuccAbove
      (fun i : Fin 3 => intervalProbability (halfCellLowerEdge 0 i) (halfCellUpperEdge 0 i))
      (0 : Fin 3)).map_eq
    simpa [e,ν,halfCellProbability,halfCellLowerEdge,halfCellUpperEdge,Fin.succAbove_ne] using h
  have h1 : Measure.map e (halfCellProbability 1) =
      (intervalProbability (1/2) 1).prod ν := by
    have h := (measurePreserving_piFinSuccAbove
      (fun i : Fin 3 => intervalProbability (halfCellLowerEdge 1 i) (halfCellUpperEdge 1 i))
      (0 : Fin 3)).map_eq
    simpa [e,ν,halfCellProbability,halfCellLowerEdge,halfCellUpperEdge,Fin.succAbove_ne] using h
  have hf : Measure.map e wholeCellProbability = (intervalProbability 0 1).prod ν :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => intervalProbability 0 1)
      (0 : Fin 3)).map_eq
  have hline : intervalProbability 0 (1/2) + intervalProbability (1/2) 1 =
      (2 : ℝ≥0∞) • intervalProbability 0 1 := by
    have hsplit :
        (volume : Measure ℝ).restrict (Ioc 0 (1/2)) + volume.restrict (Ioc (1/2) 1) =
          volume.restrict (Ioc 0 1) := by
      rw [← Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
        Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)]
    have hL : intervalProbability 0 (1/2) =
        (2 : ℝ≥0∞) • (volume : Measure ℝ).restrict (Ioc 0 (1/2)) := by
      unfold intervalProbability
      norm_num
    have hR : intervalProbability (1/2) 1 =
        (2 : ℝ≥0∞) • (volume : Measure ℝ).restrict (Ioc (1/2) 1) := by
      unfold intervalProbability
      norm_num
    rw [hL,hR,← smul_add,hsplit]
    simp [intervalProbability]
  apply e.measurableEmbedding.map_injective
  rw [Measure.map_add _ _ e.measurable,Measure.map_smul _ _ (⇑e),h0,h1,hf,
    ← Measure.add_prod,hline,Measure.prod_smul_left]

def halfCellAxialInterval (j : Fin 2) : Set ℝ :=
  Ioc (halfCellLowerEdge j 0) (halfCellUpperEdge j 0)

def halfCellRegion (j : Fin 2) : Set Phase :=
  (fun x : Phase => x 0) ⁻¹' halfCellAxialInterval j

theorem measurableSet_halfCellRegion (j : Fin 2) : MeasurableSet (halfCellRegion j) :=
  (measurable_pi_apply (0 : Fin 3)) measurableSet_Ioc

theorem halfCellProbability_eq_restrict (j : Fin 2) :
    halfCellProbability j = (2 : ℝ≥0∞) • wholeCellProbability.restrict (halfCellRegion j) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  let ν : Measure (Fin 2 → ℝ) := Measure.pi fun _ => intervalProbability 0 1
  let s := halfCellAxialInterval j
  let _ (i : Fin 3) := intervalProbability_isProbability (halfCellLowerEdge_lt_upper j i)
  let _ := intervalProbability_isProbability (a := (0 : ℝ)) (b := 1) zero_lt_one
  have hj : Measure.map e (halfCellProbability j) =
      (intervalProbability (halfCellLowerEdge j 0) (halfCellUpperEdge j 0)).prod ν := by
    have h := (measurePreserving_piFinSuccAbove
      (fun i : Fin 3 => intervalProbability (halfCellLowerEdge j i) (halfCellUpperEdge j i))
      (0 : Fin 3)).map_eq
    simp only [e,ν,halfCellProbability,halfCellLowerEdge,halfCellUpperEdge,
      Fin.succAbove_ne,↓reduceIte] at h ⊢
    exact h
  have hf : Measure.map e wholeCellProbability = (intervalProbability 0 1).prod ν :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => intervalProbability 0 1)
      (0 : Fin 3)).map_eq
  have hpre : e ⁻¹' (s ×ˢ (univ : Set (Fin 2 → ℝ))) = halfCellRegion j := by
    ext x
    simp [halfCellRegion,s,e]
  have hline : intervalProbability (halfCellLowerEdge j 0) (halfCellUpperEdge j 0) =
      (2 : ℝ≥0∞) • (intervalProbability 0 1).restrict s := by
    have hsub : s ⊆ Ioc (0 : ℝ) 1 := by
      fin_cases j <;> simp [s,halfCellAxialInterval,halfCellLowerEdge,halfCellUpperEdge] <;>
        exact Ioc_subset_Ioc (by norm_num) (by norm_num)
    have hlen : halfCellUpperEdge j 0 - halfCellLowerEdge j 0 = 1/2 := by
      simp [halfCellUpperEdge,halfCellLowerEdge]; ring
    unfold intervalProbability
    rw [hlen]
    norm_num
    rw [Measure.restrict_restrict_of_subset hsub]
    rfl
  apply e.measurableEmbedding.map_injective
  rw [hj,Measure.map_smul _ _ (⇑e),← hpre,← e.restrict_map,hf,← Measure.prod_restrict,
    Measure.restrict_univ,hline,Measure.prod_smul_left]

/-- The three weights obtained from the two half-boxes. -/
def halfCellCutWeight (i : Fin 3) (t : ℝ) : ℝ :=
  if i = 0 then (1/4)*Real.sin (2*Real.pi*t)^2 else Real.sin (Real.pi*t)^2

theorem halfCellCutWeight_eq (j : Fin 2) (i : Fin 3) (t : ℝ) :
    intervalSineWeight (halfCellLowerEdge j i) (halfCellUpperEdge j i) t =
      halfCellCutWeight i t := by
  by_cases hi : i = 0
  · subst i
    fin_cases j
    · norm_num [halfCellLowerEdge,halfCellUpperEdge,intervalSineWeight,halfCellCutWeight]
      rw [show Real.pi * (t / (1/2)) = 2*Real.pi*t by ring]
      ring
    · norm_num [halfCellLowerEdge,halfCellUpperEdge,intervalSineWeight,halfCellCutWeight]
      rw [show Real.pi * ((t-(1/2)) / (1/2)) = 2*Real.pi*t-Real.pi by ring,
        Real.sin_sub_pi]
      ring
  · simp [hi,halfCellLowerEdge,halfCellUpperEdge,intervalSineWeight,halfCellCutWeight]

/-- Exact weighted estimate on each half based on its own average. -/
theorem sineSquared_poincare_halfCell (j : Fin 2) (F : Phase → ℂ) (D : Fin 3 → Phase → ℂ)
    (hF : Measurable F) (hD : ∀ i, Continuous (D i))
    (hder : ∀ i x t, HasDerivAt (fun s => F (update x i s)) (D i (update x i t)) t)
    {M N : ℝ} (hM : ∀ x, ‖F x‖ ≤ M) (hN : ∀ i x, ‖D i x‖ ≤ N) :
    (Real.pi^2/4)*meanVariance (halfCellProbability j) F ≤
      ∑ i, ∫ x, halfCellCutWeight i (x i)*‖D i x‖ ^ 2 ∂halfCellProbability j := by
  have h := sineSquared_poincare_box (halfCellLowerEdge j) (halfCellUpperEdge j)
    (halfCellLowerEdge_lt_upper j) F D hF hD hder hM hN
  simpa only [halfCellCutWeight_eq,halfCellProbability] using h

/-- The sum of the integrals for the two normalized half-cells is twice
the integral for the full cell. -/
theorem integral_halfCell_add (F : Phase → ℝ)
    (h0 : Integrable F (halfCellProbability 0)) (h1 : Integrable F (halfCellProbability 1)) :
    (∫ x, F x ∂halfCellProbability 0) + (∫ x, F x ∂halfCellProbability 1) =
      2*(∫ x, F x ∂wholeCellProbability) := by
  rw [← integral_add_measure h0 h1,halfCellProbability_add,integral_smul_measure]
  norm_num [smul_eq_mul]

theorem halfCellCutWeight_bounds (i : Fin 3) (t : ℝ) :
    0 ≤ halfCellCutWeight i t ∧ halfCellCutWeight i t ≤ 1 := by
  have hsin (x : ℝ) : Real.sin x ^ 2 ≤ 1 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one x) 2
    simpa only [sq_abs,one_pow] using h
  by_cases hi : i = 0
  · simp only [halfCellCutWeight,hi,↓reduceIte]
    constructor
    · positivity
    · linarith only [hsin (2*Real.pi*t)]
  · simpa only [halfCellCutWeight,hi,↓reduceIte] using
      And.intro (sq_nonneg (Real.sin (Real.pi*t))) (hsin (Real.pi*t))

/-- Two half-cell averages are the only observations needed for the
degenerate weighted comparison. -/
theorem sineSquared_poincare_twoCuts (F : Phase → ℂ) (D : Fin 3 → Phase → ℂ)
    (hF : Measurable F) (hD : ∀ i, Continuous (D i))
    (hder : ∀ i x t, HasDerivAt (fun s => F (update x i s)) (D i (update x i t)) t)
    {M N : ℝ} (hM : ∀ x, ‖F x‖ ≤ M) (hN : ∀ i x, ‖D i x‖ ≤ N) :
    (Real.pi^2/4)*((∫ x, ‖F x‖ ^ 2 ∂wholeCellProbability) -
      (‖(∫ x, F x ∂halfCellProbability 0)‖ ^ 2 +
        ‖(∫ x, F x ∂halfCellProbability 1)‖ ^ 2)/2) ≤
      ∑ i, ∫ x, halfCellCutWeight i (x i)*‖D i x‖ ^ 2 ∂wholeCellProbability := by
  let E (i : Fin 3) (x : Phase) := halfCellCutWeight i (x i)*‖D i x‖ ^ 2
  have hmass (j : Fin 2) : Integrable (fun x => ‖F x‖ ^ 2) (halfCellProbability j) := by
    apply Integrable.of_bound (hF.norm.pow_const _).aestronglyMeasurable (M ^ 2)
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hM x) 2
  have henergy (i : Fin 3) (j : Fin 2) : Integrable (E i) (halfCellProbability j) := by
    have hE : Continuous (E i) := by
      by_cases h : i = 0 <;> simp only [E,halfCellCutWeight,h,↓reduceIte] <;> fun_prop
    apply Integrable.of_bound hE.aestronglyMeasurable (N ^ 2)
    exact Filter.Eventually.of_forall fun x => by
      have h := halfCellCutWeight_bounds i (x i)
      unfold E
      rw [Real.norm_of_nonneg (mul_nonneg h.1 (sq_nonneg _))]
      exact (mul_le_mul_of_nonneg_right h.2 (sq_nonneg _)).trans
        (by simpa only [one_mul] using pow_le_pow_left₀ (norm_nonneg _) (hN i x) 2)
  have hp (j : Fin 2) :
      (Real.pi^2/4)*((∫ x, ‖F x‖^2 ∂halfCellProbability j) -
          ‖(∫ x, F x ∂halfCellProbability j)‖ ^ 2) ≤
        ∑ i, ∫ x, E i x ∂halfCellProbability j := by
    have h := sineSquared_poincare_halfCell j F D hF hD hder hM hN
    rwa [meanVariance_eq_secondMoment_sub hF hM] at h
  have hsum := add_le_add (hp 0) (hp 1)
  rw [← mul_add,← Finset.sum_add_distrib] at hsum
  simp_rw [integral_halfCell_add _ (henergy _ 0) (henergy _ 1)] at hsum
  rw [← Finset.mul_sum] at hsum
  have hA := integral_halfCell_add _ (hmass 0) (hmass 1)
  change _ ≤ ∑ i, ∫ x, E i x ∂wholeCellProbability
  linarith only [hsum, congrArg (fun x : ℝ => (Real.pi^2/4)*x) hA]

end PeriodicAcoustic
