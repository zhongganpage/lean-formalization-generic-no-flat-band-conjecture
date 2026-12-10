import PeriodicAcoustic.Class58IndexGeometry
import PeriodicAcoustic.Class54WideWindowData
import PeriodicAcoustic.Class55GaussianEntries

/-! The six literal Class 58 rows, their exact finite matrices, and the
conditional extension of the connected physical window. -/

open UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class58

open Class49 Class52

attribute [local instance] circleHaarMeasureSpace

/-- Exact endpoints in hundredths, phases in quarters and pivot bounds
in thousandths, with source upper and dominant-lower padding. -/
def windowRow : Fin 6 → WideWindowRow :=
  ![⟨2070,2160,4,4,(1,0),(1,2),1134,2148,28,485,411,true⟩,
    ⟨2160,2250,2,2,(1,0),(1,2),1211,2280,31,97,358,true⟩,
    ⟨2250,2410,0,4,(1,0),(1,2),1214,2338,36,264,346,true⟩,
    ⟨2410,2432,0,0,(1,0),(1,2),1356,2482,34,305,283,true⟩,
    ⟨2432,2592,4,0,(1,0),(1,2),1402,2584,40,84,2319,true⟩,
    ⟨2592,2614,4,0,(1,0),(1,2),1402,2584,40,1079,327,true⟩]

theorem windowRow_padding (i : Fin 6) :
    (windowRow i).upperPadding = (1,0) ∧ (windowRow i).lowerPadding = (1,2) ∧
      (windowRow i).dominantOnlyLower = true := by
  fin_cases i <;> exact ⟨rfl,rfl,rfl⟩

def coreIndices (r : WideWindowRow) : Finset Index :=
  padded r.gamma1 r.gamma2 r.upper r.upperPadding.1 r.upperPadding.2

def lowerIndices (r : WideWindowRow) : Finset Index :=
  padded r.gamma1 r.gamma2 r.upper r.lowerPadding.1 r.lowerPadding.2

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
  scaledGaussianHybridEntry_cast _ _ _ _ _ m n (padded_nonzero_axial _ _ _ _ _ m.property)

/-- The numerical obligation on the two literal endpoint matrices.
The pivot margins are stored separately as exact source metadata. -/
def EndpointInertia (r : WideWindowRow) : Prop :=
  {j | (upperMatrix_isHermitian r).eigenvalues j < 0}.ncard = r.negativeCount ∧
    {j | (lowerMatrix_isHermitian r).eigenvalues j < 0}.ncard = r.negativeCount ∧
    (∀ j, (upperMatrix_isHermitian r).eigenvalues j ≠ 0) ∧
    (∀ j, (lowerMatrix_isHermitian r).eigenvalues j ≠ 0)

private theorem gamma1_range (i : Fin 6) :
    0 ≤ (windowRow i).gamma1 ∧ (windowRow i).gamma1 ≤ 1 := by
  fin_cases i <;> norm_num [windowRow,WideWindowRow.gamma1]

private theorem gamma2_range (i : Fin 6) :
    0 ≤ (windowRow i).gamma2 ∧ (windowRow i).gamma2 ≤ 1 := by
  fin_cases i <;> norm_num [windowRow,WideWindowRow.gamma2]

private theorem upper_le (i : Fin 6) : (windowRow i).upper ≤ 2614/100 := by
  fin_cases i <;> norm_num [windowRow,WideWindowRow.upper]

theorem core_subset (i : Fin 6) : coreIndices (windowRow i) ⊆ lowerIndices (windowRow i) := by
  fin_cases i <;> exact padded_core_subset _ _ _ 1 2

theorem row_meanZero_omitted (i : Fin 6) (hInertia : EndpointInertia (windowRow i)) (e : ℝ)
    (he : e ∈ Set.Icc ((windowRow i).lower : ℝ) ((windowRow i).upper : ℝ)) :
    ¬ ∃ f : FormVector (windowRow i).phase, f.val ≠ 0 ∧ ZeroAxialMean f.val ∧
      ∀ v, weakForm tensor.field v f = ((Real.pi^2*e : ℝ) : ℂ)*inner ℂ v.val f.val := by
  let r := windowRow i
  apply not_exists_meanZero_weakFibre_of_dominant_extension_inertia r.phase r.gamma1 r.gamma2
    (r.lower : ℝ) (r.upper : ℝ) e rfl rfl rfl he (coreIndices r) (lowerIndices r)
    (fun n hn => padded_nonzero_axial _ _ _ _ _ hn) (core_subset i)
    (fun n h₀ hd => padded_complete _ _ _ _ _ (gamma1_range i) (gamma2_range i) (upper_le i) n h₀ hd)
  · exact hInertia.1.trans hInertia.2.1.symm
  · exact hInertia.2.2.1
  · exact hInertia.2.2.2

theorem row_omitted (i : Fin 6) (hInertia : EndpointInertia (windowRow i)) (E : ℝ)
    (he : E/Real.pi^2 ∈ Set.Icc ((windowRow i).lower : ℝ) ((windowRow i).upper : ℝ)) :
    ∃ k : Phase, ¬ Present tensor.field k E := by
  have hAbs := row_meanZero_omitted i hInertia (E/Real.pi^2) he
  have hE : Real.pi^2*(E/Real.pi^2) = E :=
    by simpa only [mul_comm] using div_mul_cancel₀ E (pow_ne_zero 2 Real.pi_ne_zero)
  rw [hE] at hAbs
  exact exists_not_present_of_meanZero_absent (windowRow i).phase rfl E hAbs

theorem window_covered {e : ℝ} (hl : (2070:ℝ)/100 ≤ e) (hu : e ≤ (2614:ℝ)/100) :
    ∃ i : Fin 6, e ∈ Set.Icc ((windowRow i).lower : ℝ) ((windowRow i).upper : ℝ) := by
  by_cases h₁ : e ≤ (2160:ℝ)/100
  · exact ⟨0,by simpa [windowRow,WideWindowRow.lower,WideWindowRow.upper] using And.intro hl h₁⟩
  by_cases h₂ : e ≤ (2250:ℝ)/100
  · have h : (2160:ℝ)/100 ≤ e := le_of_not_ge h₁
    exact ⟨1,by simpa [windowRow,WideWindowRow.lower,WideWindowRow.upper] using And.intro h h₂⟩
  by_cases h₃ : e ≤ (2410:ℝ)/100
  · have h : (2250:ℝ)/100 ≤ e := le_of_not_ge h₂
    exact ⟨2,by simpa [windowRow,WideWindowRow.lower,WideWindowRow.upper] using And.intro h h₃⟩
  by_cases h₄ : e ≤ (2432:ℝ)/100
  · have h : (2410:ℝ)/100 ≤ e := le_of_not_ge h₃
    exact ⟨3,by simpa [windowRow,WideWindowRow.lower,WideWindowRow.upper] using And.intro h h₄⟩
  by_cases h₅ : e ≤ (2592:ℝ)/100
  · have h : (2432:ℝ)/100 ≤ e := le_of_not_ge h₄
    exact ⟨4,by simpa [windowRow,WideWindowRow.lower,WideWindowRow.upper] using And.intro h h₅⟩
  have h : (2592:ℝ)/100 ≤ e := le_of_not_ge h₅
  exact ⟨5,by simpa [windowRow,WideWindowRow.lower,WideWindowRow.upper] using And.intro h hu⟩

/-- Once the six endpoint inertias are certified, the fixed tensor's
previous connected window extends through the precise source endpoint. -/
theorem noFlatOn_Class58_of_endpointInertia
    (h55 : NoFlatOn tensor.field (Set.Icc 0 (((2070:ℝ)/100)*Real.pi^2)))
    (h58 : ∀ i : Fin 6, EndpointInertia (windowRow i)) :
    NoFlatOn tensor.field (Set.Icc 0 (((2614:ℝ)/100)*Real.pi^2)) := by
  intro E hE
  by_cases hl : E ≤ ((2070:ℝ)/100)*Real.pi^2
  · exact h55 E ⟨hE.1,hl⟩
  have hp := sq_pos_of_pos Real.pi_pos
  obtain ⟨i,hi⟩ := window_covered
    ((le_div_iff₀ hp).mpr (le_of_not_ge hl)) ((div_le_iff₀ hp).mpr hE.2)
  exact row_omitted i (h58 i) E hi

end PeriodicAcoustic.Class58
