import PeriodicAcoustic.HalfCellWeakFibre
import PeriodicAcoustic.Class540HalfPeriodComparison

/-! Comparison of the material lower diagonal in Class 540 with the
degenerate cut form. -/

noncomputable section

namespace PeriodicAcoustic.Class540

/-- The positive axial coefficient used at the periodic phase. -/
def lowerAxialConductivity (ε δ t : ℝ) : ℝ :=
  ε + (Real.sin (Real.pi*t))^2*((Real.cos (Real.pi*t))^2+δ*(Real.sin (Real.pi*t))^2)

theorem continuous_lowerAxialConductivity (ε δ : ℝ) :
    Continuous (lowerAxialConductivity ε δ) := by
  unfold lowerAxialConductivity
  fun_prop

theorem lowerAxialConductivity_pos {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) (t : ℝ) :
    0 < lowerAxialConductivity ε δ t :=
  add_pos_of_pos_of_nonneg hε
    (mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (mul_nonneg hδ (sq_nonneg _))))

theorem lowerAxialConductivity_periodic (ε δ : ℝ) :
    Function.Periodic (lowerAxialConductivity ε δ) 1 := by
  intro t
  simp only [lowerAxialConductivity,mul_add,mul_one,Real.sin_add_pi,Real.cos_add_pi,neg_sq]

theorem lowerAxialConductivity_reflect (ε δ t : ℝ) :
    lowerAxialConductivity ε δ (1-t) = lowerAxialConductivity ε δ t := by
  simp only [lowerAxialConductivity,mul_sub,mul_one,Real.sin_pi_sub,Real.cos_pi_sub,neg_sq]

theorem cutAxialWeight_le_lowerAxialConductivity {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (t : ℝ) :
    halfCellCutWeight 0 t ≤ lowerAxialConductivity ε δ t := by
  simp only [halfCellCutWeight,↓reduceIte,lowerAxialConductivity]
  rw [show 2*Real.pi*t = 2*(Real.pi*t) by ring,Real.sin_two_mul]
  nlinarith only [mul_nonneg hδ (sq_nonneg ((Real.sin (Real.pi*t))^2)),hε]

def lowerComparisonWeight (ε δ : ℝ) (x : Cell) (i : Fin 3) : ℝ :=
  if i = 0 then lowerAxialConductivity ε δ (cubeRepresentative x 0)
    else (Real.sin (Real.pi*cubeRepresentative x i))^2

/-- The pointwise lower diagonal from the material hypotheses of Class 540. -/
def lowerComparisonField (ε δ : ℝ) (x : Cell) (i j : Fin 3) : ℝ :=
  if i = j then lowerComparisonWeight ε δ x i else 0

theorem cutField_le_lowerComparisonField {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (x : Cell) (i : Fin 3) :
    halfCellCutField x i i ≤ lowerComparisonField ε δ x i i := by
  by_cases hi : i = 0
  · subst i
    simpa only [halfCellCutField,lowerComparisonField,lowerComparisonWeight,↓reduceIte] using
      cutAxialWeight_le_lowerAxialConductivity hε hδ (cubeRepresentative x 0)
  · simp [halfCellCutField,lowerComparisonField,lowerComparisonWeight,halfCellCutWeight,hi]

theorem lowerComparison_implies_cut {A : Field} {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hA : RealElliptic (affineField A (lowerComparisonField ε δ) (-1)) 0) :
    RealElliptic (affineField A halfCellCutField (-1)) 0 := by
  intro x v
  have hA' := hA x v
  have hdiag (i : Fin 3) : 0 ≤
      ∑ j, (lowerComparisonField ε δ x i j-halfCellCutField x i j)*(v i*v j) := by
    rw [Finset.sum_eq_single i]
    · exact mul_nonneg (sub_nonneg.mpr (cutField_le_lowerComparisonField hε hδ x i))
        (mul_self_nonneg _)
    · intro j _ hj
      simp [lowerComparisonField,halfCellCutField,Ne.symm hj]
    · simp
  have hsum : 0 ≤
      ∑ i, ∑ j, (lowerComparisonField ε δ x i j-halfCellCutField x i j)*(v i*v j) :=
    Finset.sum_nonneg (fun i _ => hdiag i)
  simp only [zero_mul,affineField,neg_mul,one_mul] at hA' ⊢
  calc
    _ ≤ (∑ i, ∑ j, (A x i j + -lowerComparisonField ε δ x i j)*(v i*v j)) +
        ∑ i, ∑ j, (lowerComparisonField ε δ x i j-halfCellCutField x i j)*(v i*v j) :=
      add_nonneg hA' hsum
    _ = _ := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The complement comparison required in the Class 540 two-phase
argument follows from its literal lower material diagonal. -/
theorem cutComparison_of_material (A : Field) (hA : BoundedField A) (k : Phase)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hcmp : RealElliptic (affineField A (lowerComparisonField ε δ) (-1)) 0)
    (g : formGraph 0) (hg : physicalHalfCellObservations k g = 0) :
    let u := fibreChart k g
    (Real.pi^2/4)*‖u.val‖^2 ≤ (weakForm A u u).re :=
  halfCellCutField_chart_complement A hA k (lowerComparison_implies_cut hε hδ hcmp) g hg

end PeriodicAcoustic.Class540
