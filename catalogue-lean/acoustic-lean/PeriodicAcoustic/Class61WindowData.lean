import PeriodicAcoustic.Class61IndexGeometry
import PeriodicAcoustic.Class54WideWindowData
import PeriodicAcoustic.Class55GaussianEntries

/-! The nine literal Class 61 rows, their exact finite matrices, and the
conditional extension of the connected physical window. -/

open UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class61

open Class49 Class52

attribute [local instance] circleHaarMeasureSpace
attribute [local irreducible] diagonalSeed
set_option maxRecDepth 1600

/-- Exact endpoints in hundredths, phases in quarters and pivot bounds
in thousandths, with source upper and dominant-lower padding. -/
def windowRow : Fin 9 → WideWindowRow :=
  ![⟨2614,2654,0,2,(1,0),(1,2),1455,2673,44,709,207,true⟩,
    ⟨2654,2694,3,3,(1,0),(1,2),1429,2623,43,567,206,true⟩,
    ⟨2694,2734,4,0,(1,0),(1,2),1510,2734,42,1791,392,true⟩,
    ⟨2734,2752,0,0,(1,0),(1,2),1536,2790,52,657,876,true⟩,
    ⟨2752,2827,4,4,(1,0),(1,2),1586,2888,46,635,31,true⟩,
    ⟨2827,2867,2,4,(1,0),(1,2),1547,2811,49,48,196,true⟩,
    ⟨2867,2907,1,4,(1,0),(1,2),1590,2872,48,374,462,true⟩,
    ⟨2907,2925,3,4,(1,0),(1,2),1603,2905,49,25,389,true⟩,
    ⟨2925,2943,1,0,(1,0),(1,2),1595,2857,56,139,196,true⟩]

theorem windowRow_padding (i : Fin 9) :
    (windowRow i).upperPadding = (1,0) ∧ (windowRow i).lowerPadding = (1,2) ∧
      (windowRow i).dominantOnlyLower = true := by
  fin_cases i <;> exact ⟨rfl,rfl,rfl⟩

def coreIndices (r : WideWindowRow) : Finset Index :=
  paddedCore r.gamma1 r.gamma2 r.upper

def lowerIndices (r : WideWindowRow) : Finset Index :=
  paddedLower r.gamma1 r.gamma2 r.upper

def upperLabels (r : WideWindowRow) : List Index :=
  class52OrderedLabels r.gamma1 r.gamma2 (coreIndices r)

def lowerLabels (r : WideWindowRow) : List Index :=
  class52OrderedLabels r.gamma1 r.gamma2 (lowerIndices r)

noncomputable def upperMatrix (r : WideWindowRow) : Matrix (coreIndices r) (coreIndices r) ℂ :=
  finiteStencilMatrix r.gamma1 r.gamma2 r.lower (coreIndices r)
    (fun j => reachedStencilOutputs (squareStencil j) (coreIndices r))

noncomputable def lowerMatrix (r : WideWindowRow) : Matrix (lowerIndices r) (lowerIndices r) ℂ :=
  dominantExtendedLowerMatrix r.gamma1 r.gamma2 r.upper (coreIndices r) (lowerIndices r)

theorem upperMatrix_isHermitian (r : WideWindowRow) : (upperMatrix r).IsHermitian :=
  finiteStencilMatrix_isHermitian _ _ _ _ _

theorem lowerMatrix_isHermitian (r : WideWindowRow) : (lowerMatrix r).IsHermitian :=
  dominantExtendedLowerMatrix_isHermitian _ _ _ _ _

/-- Exact executable initial entries, in 50-scaled matrix units. -/
def scaledUpperEntry (r : WideWindowRow) (m n : Index) : ℚ × ℚ :=
  scaledGaussianMatrixEntry r.gamma1 r.gamma2 r.lower (coreIndices r) false m n

def scaledLowerEntry (r : WideWindowRow) (m n : Index) : ℚ × ℚ :=
  scaledGaussianHybridEntry r.gamma1 r.gamma2 r.upper (coreIndices r) (lowerIndices r) m n

theorem scaledUpperEntry_cast (r : WideWindowRow) (m n : coreIndices r) :
    let z := scaledUpperEntry r m n
    (⟨(z.1 : ℝ),(z.2 : ℝ)⟩ : ℂ) = (50:ℂ)*upperMatrix r m n := by
  unfold scaledUpperEntry upperMatrix
  have h : gaussianMatrixOutputs (coreIndices r) false =
      fun j => reachedStencilOutputs (squareStencil j) (coreIndices r) :=
    funext (gaussianMatrixOutputs_upper_eq _)
  rw [← h]
  exact scaledGaussianMatrixEntry_cast _ _ _ _ false m n

theorem scaledLowerEntry_cast (r : WideWindowRow) (m n : lowerIndices r) :
    let z := scaledLowerEntry r m n
    (⟨(z.1 : ℝ),(z.2 : ℝ)⟩ : ℂ) = (50:ℂ)*lowerMatrix r m n :=
  scaledGaussianHybridEntry_cast _ _ _ _ _ m n (paddedLower_nonzero_axial _ _ _ m.property)

/-- The numerical obligation on the two literal endpoint matrices.
The pivot margins are stored separately as exact source metadata. -/
def EndpointInertia (r : WideWindowRow) : Prop :=
  {j | (upperMatrix_isHermitian r).eigenvalues j < 0}.ncard = r.negativeCount ∧
    {j | (lowerMatrix_isHermitian r).eigenvalues j < 0}.ncard = r.negativeCount ∧
    (∀ j, (upperMatrix_isHermitian r).eigenvalues j ≠ 0) ∧
    (∀ j, (lowerMatrix_isHermitian r).eigenvalues j ≠ 0)

private theorem gamma1_range (i : Fin 9) :
    0 ≤ (windowRow i).gamma1 ∧ (windowRow i).gamma1 ≤ 1 := by
  fin_cases i <;> norm_num [windowRow,WideWindowRow.gamma1]

private theorem gamma2_range (i : Fin 9) :
    0 ≤ (windowRow i).gamma2 ∧ (windowRow i).gamma2 ≤ 1 := by
  fin_cases i <;> norm_num [windowRow,WideWindowRow.gamma2]

private theorem upper_le (i : Fin 9) : (windowRow i).upper ≤ 30 := by
  fin_cases i <;> norm_num [windowRow,WideWindowRow.upper]

theorem core_subset (i : Fin 9) : coreIndices (windowRow i) ⊆ lowerIndices (windowRow i) := by
  exact paddedCore_subset_paddedLower _ _ _

theorem row_meanZero_omitted (i : Fin 9) (hInertia : EndpointInertia (windowRow i)) (e : ℝ)
    (he : e ∈ Set.Icc ((windowRow i).lower : ℝ) ((windowRow i).upper : ℝ)) :
    ¬ ∃ f : FormVector (windowRow i).phase, f.val ≠ 0 ∧ ZeroAxialMean f.val ∧
      ∀ v, weakForm tensor.field v f = ((Real.pi^2*e : ℝ) : ℂ)*inner ℂ v.val f.val := by
  let r := windowRow i
  apply not_exists_meanZero_weakFibre_of_dominant_extension_inertia r.phase r.gamma1 r.gamma2
    (r.lower : ℝ) (r.upper : ℝ) e rfl rfl rfl he (coreIndices r) (lowerIndices r)
    (fun n hn => paddedCore_nonzero_axial r.gamma1 r.gamma2 r.upper (r := n) hn) (core_subset i)
    (fun n h₀ hd => core_subset i
      (paddedCore_complete r.gamma1 r.gamma2 r.upper n h₀
        (gamma1_range i) (gamma2_range i) (upper_le i) hd))
  · exact hInertia.1.trans hInertia.2.1.symm
  · exact hInertia.2.2.1
  · exact hInertia.2.2.2

theorem row_omitted (i : Fin 9) (hInertia : EndpointInertia (windowRow i)) (E : ℝ)
    (he : E/Real.pi^2 ∈ Set.Icc ((windowRow i).lower : ℝ) ((windowRow i).upper : ℝ)) :
    ∃ k : Phase, ¬ Present tensor.field k E := by
  have hAbs := row_meanZero_omitted i hInertia (E/Real.pi^2) he
  have hE : Real.pi^2*(E/Real.pi^2) = E :=
    by simpa only [mul_comm] using div_mul_cancel₀ E (pow_ne_zero 2 Real.pi_ne_zero)
  rw [hE] at hAbs
  exact exists_not_present_of_meanZero_absent (windowRow i).phase rfl E hAbs

theorem window_covered {e : ℝ} (hl : (2614:ℝ)/100 ≤ e) (hu : e ≤ (2943:ℝ)/100) :
    ∃ i : Fin 9, e ∈ Set.Icc ((windowRow i).lower : ℝ) ((windowRow i).upper : ℝ) := by
  by_cases h0 : e ≤ (2654:ℝ)/100
  · exact ⟨0,by simpa [windowRow,WideWindowRow.lower,WideWindowRow.upper] using And.intro hl h0⟩
  by_cases h1 : e ≤ (2694:ℝ)/100
  · have h : (2654:ℝ)/100 ≤ e := le_of_not_ge h0
    exact ⟨1,by simpa [windowRow,WideWindowRow.lower,WideWindowRow.upper] using And.intro h h1⟩
  by_cases h2 : e ≤ (2734:ℝ)/100
  · have h : (2694:ℝ)/100 ≤ e := le_of_not_ge h1
    exact ⟨2,by simpa [windowRow,WideWindowRow.lower,WideWindowRow.upper] using And.intro h h2⟩
  by_cases h3 : e ≤ (2752:ℝ)/100
  · have h : (2734:ℝ)/100 ≤ e := le_of_not_ge h2
    exact ⟨3,by simpa [windowRow,WideWindowRow.lower,WideWindowRow.upper] using And.intro h h3⟩
  by_cases h4 : e ≤ (2827:ℝ)/100
  · have h : (2752:ℝ)/100 ≤ e := le_of_not_ge h3
    exact ⟨4,by simpa [windowRow,WideWindowRow.lower,WideWindowRow.upper] using And.intro h h4⟩
  by_cases h5 : e ≤ (2867:ℝ)/100
  · have h : (2827:ℝ)/100 ≤ e := le_of_not_ge h4
    exact ⟨5,by simpa [windowRow,WideWindowRow.lower,WideWindowRow.upper] using And.intro h h5⟩
  by_cases h6 : e ≤ (2907:ℝ)/100
  · have h : (2867:ℝ)/100 ≤ e := le_of_not_ge h5
    exact ⟨6,by simpa [windowRow,WideWindowRow.lower,WideWindowRow.upper] using And.intro h h6⟩
  by_cases h7 : e ≤ (2925:ℝ)/100
  · have h : (2907:ℝ)/100 ≤ e := le_of_not_ge h6
    exact ⟨7,by simpa [windowRow,WideWindowRow.lower,WideWindowRow.upper] using And.intro h h7⟩
  have h : (2925:ℝ)/100 ≤ e := le_of_not_ge h7
  exact ⟨8,by simpa [windowRow,WideWindowRow.lower,WideWindowRow.upper] using And.intro h hu⟩

/-- Once the nine endpoint inertias are certified, the fixed tensor's
previous connected window extends through the precise source endpoint. -/
theorem noFlatOn_Class61_of_endpointInertia
    (h58 : NoFlatOn tensor.field (Set.Icc 0 (((2614:ℝ)/100)*Real.pi^2)))
    (h61 : ∀ i : Fin 9, EndpointInertia (windowRow i)) :
    NoFlatOn tensor.field (Set.Icc 0 (((2943:ℝ)/100)*Real.pi^2)) := by
  intro E hE
  by_cases hl : E ≤ ((2614:ℝ)/100)*Real.pi^2
  · exact h58 E ⟨hE.1,hl⟩
  have hp := sq_pos_of_pos Real.pi_pos
  obtain ⟨i,hi⟩ := window_covered
    ((le_div_iff₀ hp).mpr (le_of_not_ge hl)) ((div_le_iff₀ hp).mpr hE.2)
  exact row_omitted i (h61 i) E hi

end PeriodicAcoustic.Class61
