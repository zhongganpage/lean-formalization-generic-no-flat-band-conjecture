import PeriodicAcoustic.Class55DominantRetention
import PeriodicAcoustic.Class52PivotOrder
import PeriodicAcoustic.Class52FullFibreTransfer

/-! Literal wide-window rows for the fixed Class 49 coefficient.
Endpoints are stored in hundredths and phase coordinates in quarters. -/

open UnitAddTorus MeasureTheory
open scoped InnerProductSpace

noncomputable section

namespace PeriodicAcoustic.Class52

open Class49

attribute [local instance] circleHaarMeasureSpace

structure WideWindowRow where
  lowerHundredth : ℕ
  upperHundredth : ℕ
  gamma1Quarter : ℕ
  gamma2Quarter : ℕ
  upperPadding : ℕ × ℕ
  lowerPadding : ℕ × ℕ
  upperSize : ℕ
  lowerSize : ℕ
  negativeCount : ℕ
  upperPivotThousandth : ℕ
  lowerPivotThousandth : ℕ
  dominantOnlyLower : Bool

/-- The five Class 54 rows in source order. -/
def class54WindowRow : Fin 5 → WideWindowRow :=
  ![⟨1490,1550,0,4,(2,0),(2,0),1780,1780,16,289,99,false⟩,
    ⟨1550,1582,1,3,(1,3),(1,3),2011,2011,16,134,261,false⟩,
    ⟨1582,1722,0,0,(1,3),(1,3),2082,2082,20,428,134,false⟩,
    ⟨1722,1812,0,0,(1,3),(1,3),2310,2310,20,156,3306,false⟩,
    ⟨1812,1952,4,4,(1,0),(1,3),998,2382,28,490,751,false⟩]

/-- The two Class 55 rows. Their lower blocks use the dominant-only
extension of the core. -/
def class55WindowRow : Fin 2 → WideWindowRow :=
  ![⟨1812,1912,3,4,(1,0),(1,2),979,1911,27,42,45,true⟩,
    ⟨1952,2070,4,4,(1,0),(1,2),1086,2084,28,1792,752,true⟩]

namespace WideWindowRow

def lower (r : WideWindowRow) : ℚ := (r.lowerHundredth : ℚ)/100
def upper (r : WideWindowRow) : ℚ := (r.upperHundredth : ℚ)/100
def gamma1 (r : WideWindowRow) : ℚ := (r.gamma1Quarter : ℚ)/4
def gamma2 (r : WideWindowRow) : ℚ := (r.gamma2Quarter : ℚ)/4

def phase (r : WideWindowRow) : Phase :=
  ![0,Real.pi*(r.gamma1 : ℝ),Real.pi*(r.gamma2 : ℝ)]

def upperIndices (r : WideWindowRow) : Finset Index :=
  widePadded r.gamma1 r.gamma2 r.upper r.upperPadding.1 r.upperPadding.2

def lowerIndices (r : WideWindowRow) : Finset Index :=
  widePadded r.gamma1 r.gamma2 r.upper r.lowerPadding.1 r.lowerPadding.2

/-- Initial source list, used to break ties in the fill order. -/
def upperLabels (r : WideWindowRow) : List Index :=
  class52OrderedLabels r.gamma1 r.gamma2 r.upperIndices

def lowerLabels (r : WideWindowRow) : List Index :=
  class52OrderedLabels r.gamma1 r.gamma2 r.lowerIndices

def upperOutputs (r : WideWindowRow) (j : Fin 5) : Finset Index :=
  reachedStencilOutputs (squareStencil j) r.upperIndices

def lowerOutputs (r : WideWindowRow) (j : Fin 5) : Finset Index :=
  if r.dominantOnlyLower then dominantRetainedOutputs r.upperIndices r.lowerIndices j
  else gaussianMatrixOutputs r.lowerIndices true j

def upperMatrix (r : WideWindowRow) : Matrix r.upperIndices r.upperIndices ℂ :=
  finiteStencilMatrix r.gamma1 r.gamma2 r.lower r.upperIndices r.upperOutputs

def lowerMatrix (r : WideWindowRow) : Matrix r.lowerIndices r.lowerIndices ℂ :=
  finiteStencilMatrix r.gamma1 r.gamma2 r.upper r.lowerIndices r.lowerOutputs

theorem upperMatrix_isHermitian (r : WideWindowRow) : r.upperMatrix.IsHermitian :=
  finiteStencilMatrix_isHermitian _ _ _ _ _

theorem lowerMatrix_isHermitian (r : WideWindowRow) : r.lowerMatrix.IsHermitian :=
  finiteStencilMatrix_isHermitian _ _ _ _ _

/-- The unproved numerical obligations for each listed row. -/
def EndpointInertia (r : WideWindowRow) : Prop :=
  {j | r.upperMatrix_isHermitian.eigenvalues j < 0}.ncard = r.negativeCount ∧
    {j | r.lowerMatrix_isHermitian.eigenvalues j < 0}.ncard = r.negativeCount ∧
    (∀ j, r.upperMatrix_isHermitian.eigenvalues j ≠ 0) ∧
    (∀ j, r.lowerMatrix_isHermitian.eigenvalues j ≠ 0)

/-- The source's 50-scaled diagonal is a multiple of one eighth at any
quarter-integral phase and hundredth-integral shifted energy. -/
theorem diagonal_eighthInteger (r : WideWindowRow) (e : ℕ) (n : Index) :
    400*(rationalStencilDiagonal r.gamma1 r.gamma2 n-(e : ℚ)/100) =
      (((32*(n 0)^2+25*(8*n 1+(r.gamma1Quarter : ℤ))^2+
        25*(8*n 2+(r.gamma2Quarter : ℤ))^2-4*e) : ℤ) : ℚ) := by
  unfold rationalStencilDiagonal gamma1 gamma2
  push_cast
  ring

/-- The analytic comparison for a row whose two exact finite endpoint
inertias have been established. -/
theorem meanZero_omitted (r : WideWindowRow)
    (hγ₁ : 0 ≤ r.gamma1 ∧ r.gamma1 ≤ 1) (hγ₂ : 0 ≤ r.gamma2 ∧ r.gamma2 ≤ 1)
    (hu : r.upper ≤ 207/10)
    (hCore : r.dominantOnlyLower = true → r.upperIndices ⊆ r.lowerIndices)
    (hInertia : r.EndpointInertia) (e : ℝ) (he : e ∈ Set.Icc (r.lower : ℝ) (r.upper : ℝ)) :
    ¬ ∃ f : FormVector r.phase, f.val ≠ 0 ∧ ZeroAxialMean f.val ∧
      ∀ v, weakForm tensor.field v f = ((Real.pi^2*e : ℝ) : ℂ)*inner ℂ v.val f.val := by
  apply not_exists_meanZero_weakFibre_of_distinct_endpoint_inertia r.phase r.gamma1 r.gamma2
    (r.lower : ℝ) (r.upper : ℝ) e rfl rfl rfl he r.upperIndices r.lowerIndices
    (fun n hn => widePadded_nonzero_axial _ _ _ _ _ hn)
    (fun n h₀ hd => widePadded_complete _ _ _ _ _ hγ₁ hγ₂ hu n h₀ hd)
    r.lowerOutputs
  · intro j s hs
    unfold lowerOutputs at hs
    by_cases h : r.dominantOnlyLower = true
    · simp only [h,ite_true] at hs
      exact dominantRetainedOutputs_retained (hCore h) j s hs
    · simp only [h] at hs
      exact (mem_gaussianMatrixOutputs_lower_iff _ _ _).mp hs |>.2
  · exact hInertia.1.trans hInertia.2.1.symm
  · exact hInertia.2.2.1
  · exact hInertia.2.2.2

end WideWindowRow

theorem class54_gamma1_range (i : Fin 5) :
    0 ≤ (class54WindowRow i).gamma1 ∧ (class54WindowRow i).gamma1 ≤ 1 := by
  fin_cases i <;> norm_num [class54WindowRow,WideWindowRow.gamma1]

theorem class54_gamma2_range (i : Fin 5) :
    0 ≤ (class54WindowRow i).gamma2 ∧ (class54WindowRow i).gamma2 ≤ 1 := by
  fin_cases i <;> norm_num [class54WindowRow,WideWindowRow.gamma2]

theorem class54_upper_le (i : Fin 5) : (class54WindowRow i).upper ≤ 207/10 := by
  fin_cases i <;> norm_num [class54WindowRow,WideWindowRow.upper]

theorem class54_dominantOnlyLower_false (i : Fin 5) : (class54WindowRow i).dominantOnlyLower = false := by
  fin_cases i <;> rfl

theorem class55_gamma1_range (i : Fin 2) :
    0 ≤ (class55WindowRow i).gamma1 ∧ (class55WindowRow i).gamma1 ≤ 1 := by
  fin_cases i <;> norm_num [class55WindowRow,WideWindowRow.gamma1]

theorem class55_gamma2_range (i : Fin 2) :
    0 ≤ (class55WindowRow i).gamma2 ∧ (class55WindowRow i).gamma2 ≤ 1 := by
  fin_cases i <;> norm_num [class55WindowRow,WideWindowRow.gamma2]

theorem class55_upper_le (i : Fin 2) : (class55WindowRow i).upper ≤ 207/10 := by
  fin_cases i <;> norm_num [class55WindowRow,WideWindowRow.upper]

theorem class55_core_subset (i : Fin 2) :
    (class55WindowRow i).upperIndices ⊆ (class55WindowRow i).lowerIndices := by
  fin_cases i <;> exact widePadded_core_subset _ _ _ _ _

/-- Every energy in the Class 54 extension belongs to one of the five
stated closed intervals. -/
theorem class54_covered {e : ℝ} (hl : (1490:ℝ)/100 ≤ e) (hu : e ≤ (1952:ℝ)/100) :
    ∃ i : Fin 5, e ∈ Set.Icc ((class54WindowRow i).lower : ℝ) ((class54WindowRow i).upper : ℝ) := by
  by_cases h₁ : e ≤ (1550:ℝ)/100
  · exact ⟨0,by simpa [class54WindowRow,WideWindowRow.lower,WideWindowRow.upper] using (And.intro hl h₁)⟩
  by_cases h₂ : e ≤ (1582:ℝ)/100
  · have h : (1550:ℝ)/100 ≤ e := le_of_not_ge h₁
    exact ⟨1,by simpa [class54WindowRow,WideWindowRow.lower,WideWindowRow.upper] using (And.intro h h₂)⟩
  by_cases h₃ : e ≤ (1722:ℝ)/100
  · have h : (1582:ℝ)/100 ≤ e := le_of_not_ge h₂
    exact ⟨2,by simpa [class54WindowRow,WideWindowRow.lower,WideWindowRow.upper] using (And.intro h h₃)⟩
  by_cases h₄ : e ≤ (1812:ℝ)/100
  · have h : (1722:ℝ)/100 ≤ e := le_of_not_ge h₃
    exact ⟨3,by simpa [class54WindowRow,WideWindowRow.lower,WideWindowRow.upper] using (And.intro h h₄)⟩
  have h : (1812:ℝ)/100 ≤ e := le_of_not_ge h₄
  exact ⟨4,by simpa [class54WindowRow,WideWindowRow.lower,WideWindowRow.upper] using (And.intro h hu)⟩

private theorem omit_of_wideRow (r : WideWindowRow)
    (hγ₁ : 0 ≤ r.gamma1 ∧ r.gamma1 ≤ 1) (hγ₂ : 0 ≤ r.gamma2 ∧ r.gamma2 ≤ 1)
    (hu : r.upper ≤ 207/10)
    (hCore : r.dominantOnlyLower = true → r.upperIndices ⊆ r.lowerIndices)
    (hInertia : r.EndpointInertia) (E : ℝ)
    (he : E / Real.pi^2 ∈ Set.Icc (r.lower : ℝ) (r.upper : ℝ)) :
    ∃ k : Phase, ¬ Present tensor.field k E := by
  have hAbs := r.meanZero_omitted hγ₁ hγ₂ hu hCore hInertia (E / Real.pi^2) he
  have hE : Real.pi^2*(E / Real.pi^2) = E :=
    by simpa only [mul_comm] using div_mul_cancel₀ E (pow_ne_zero 2 Real.pi_ne_zero)
  rw [hE] at hAbs
  exact exists_not_present_of_meanZero_absent r.phase rfl E hAbs

/-- The five Class 54 rows extend the Class 52 window up to 19.52π²
once the numerical endpoint inertia obligations are discharged. -/
theorem noFlatOn_Class54_of_endpointInertia
    (h52 : NoFlatOn tensor.field (Set.Icc 0 (((1490:ℝ)/100)*Real.pi^2)))
    (h54 : ∀ i : Fin 5, (class54WindowRow i).EndpointInertia) :
    NoFlatOn tensor.field (Set.Icc 0 (((1952:ℝ)/100)*Real.pi^2)) := by
  intro E hE
  by_cases hl : E ≤ ((1490:ℝ)/100)*Real.pi^2
  · exact h52 E ⟨hE.1,hl⟩
  have hp := sq_pos_of_pos Real.pi_pos
  obtain ⟨i,hi⟩ := class54_covered
    ((le_div_iff₀ hp).mpr (le_of_not_ge hl)) ((div_le_iff₀ hp).mpr hE.2)
  exact omit_of_wideRow _ (class54_gamma1_range i) (class54_gamma2_range i) (class54_upper_le i)
    (fun h => by simp [class54_dominantOnlyLower_false i] at h)
    (h54 i) E hi

/-- Each Class 55 row yields full physical omission throughout its closed
window when its exact endpoint inertia is available. -/
theorem class55_row_omitted (i : Fin 2) (h : (class55WindowRow i).EndpointInertia)
    (E : ℝ) (he : E / Real.pi^2 ∈
      Set.Icc ((class55WindowRow i).lower : ℝ) ((class55WindowRow i).upper : ℝ)) :
    ∃ k : Phase, ¬ Present tensor.field k E :=
  omit_of_wideRow _ (class55_gamma1_range i) (class55_gamma2_range i) (class55_upper_le i)
    (fun _ => class55_core_subset i) h E he

/-- The second Class 55 row continues the connected window to 20.70π². -/
theorem noFlatOn_Class55_of_endpointInertia
    (h54 : NoFlatOn tensor.field (Set.Icc 0 (((1952:ℝ)/100)*Real.pi^2)))
    (h55 : (class55WindowRow 1).EndpointInertia) :
    NoFlatOn tensor.field (Set.Icc 0 (((2070:ℝ)/100)*Real.pi^2)) := by
  intro E hE
  by_cases hl : E ≤ ((1952:ℝ)/100)*Real.pi^2
  · exact h54 E ⟨hE.1,hl⟩
  have hp := sq_pos_of_pos Real.pi_pos
  apply class55_row_omitted 1 h55 E
  have h1 : (1952:ℝ)/100 ≤ E / Real.pi^2 := (le_div_iff₀ hp).mpr (le_of_not_ge hl)
  have h2 : E / Real.pi^2 ≤ (2070:ℝ)/100 := (div_le_iff₀ hp).mpr hE.2
  simpa [class55WindowRow,WideWindowRow.lower,WideWindowRow.upper] using (And.intro h1 h2)

end PeriodicAcoustic.Class52
