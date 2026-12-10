import PeriodicAcoustic.Class54IndexGeometry
import PeriodicAcoustic.Class52GaussianEntries
import PeriodicAcoustic.Class54DistinctInputInertia

/-! The Class 55 lower comparison extends the dominant square to the
larger set while keeping the other four squares on the finite core. -/

open UnitAddTorus MeasureTheory
open scoped InnerProductSpace

noncomputable section

namespace PeriodicAcoustic.Class52

open Class49

attribute [local instance] circleHaarMeasureSpace

/-- A row wholly retained in one input set is also wholly retained in any
larger input set. Zero axial inputs stay deleted in either set. -/
theorem retainStencilOutput_mono {L : List (Index × ℂ)} {F G : Finset Index}
    {l : Index} (hFG : F ⊆ G) (hl : retainStencilOutput L F l) :
    retainStencilOutput L G l :=
  fun p hp hax => hFG (hl p hp hax)

/-- Only the dominant square extends beyond the smaller core. -/
def dominantRetainedOutputs (F G : Finset Index) (j : Fin 5) : Finset Index :=
  gaussianMatrixOutputs (if j = 0 then G else F) true j

theorem dominantRetainedOutputs_retained {F G : Finset Index} (hFG : F ⊆ G)
    (j : Fin 5) (l : Index) (hl : l ∈ dominantRetainedOutputs F G j) :
    retainStencilOutput (squareStencil j) G l := by
  by_cases hj : j = 0
  · exact (mem_gaussianMatrixOutputs_lower_iff G j l).mp (by simpa [dominantRetainedOutputs,hj] using hl) |>.2
  · have h := (mem_gaussianMatrixOutputs_lower_iff F j l).mp
      (by simpa [dominantRetainedOutputs,hj] using hl)
    exact retainStencilOutput_mono hFG h.2

/-- Enlarging only the dominant padding adds eligible dominant output
squares and preserves all four other retained output sets. -/
theorem dominantRetainedOutputs_mono (F : Finset Index) {G G' : Finset Index}
    (hG : G ⊆ G') (j : Fin 5) :
    dominantRetainedOutputs F G j ⊆ dominantRetainedOutputs F G' j := by
  intro l hl
  by_cases hj : j = 0
  · have h := (mem_gaussianMatrixOutputs_lower_iff G j l).mp
      (by simpa [dominantRetainedOutputs,hj] using hl)
    rw [dominantRetainedOutputs,ite_eq_left hj,mem_gaussianMatrixOutputs_lower_iff]
    refine ⟨?_,retainStencilOutput_mono hG h.2⟩
    obtain ⟨r,hr,hr'⟩ := Finset.mem_biUnion.mp h.1
    exact Finset.mem_biUnion.mpr ⟨r,hG hr,hr'⟩
  · simpa [dominantRetainedOutputs,hj] using hl

/-- The Class 55 lower finite block on the enlarged set. -/
noncomputable def dominantExtendedLowerMatrix (γ₁ γ₂ u : ℝ) (F G : Finset Index) :
    Matrix G G ℂ :=
  finiteStencilMatrix γ₁ γ₂ u G (dominantRetainedOutputs F G)

theorem dominantExtendedLowerMatrix_isHermitian (γ₁ γ₂ u : ℝ) (F G : Finset Index) :
    (dominantExtendedLowerMatrix γ₁ γ₂ u F G).IsHermitian :=
  finiteStencilMatrix_isHermitian _ _ _ _ _

/-- A Class 55 comparison uses the core for upper trials, and its
dominant extension for the lower block. The whole exterior controls
the shifted form outside the larger set. -/
theorem not_exists_meanZero_weakFibre_of_dominant_extension_inertia
    (k : Phase) (γ₁ γ₂ l u e : ℝ)
    (hk₀ : k 0 = 0) (hk₁ : k 1 = Real.pi*γ₁) (hk₂ : k 2 = Real.pi*γ₂)
    (he : e ∈ Set.Icc l u)
    (F G : Finset Index) (hF : ∀ r ∈ F, r 0 ≠ 0)
    (hFG : F ⊆ G)
    (hG : ∀ r : Index, r 0 ≠ 0 → physicalStencilDiagonal γ₁ γ₂ r ≤ u → r ∈ G)
    (hcount :
      {i | (finiteStencilMatrix_isHermitian γ₁ γ₂ l F
        (fun j => reachedStencilOutputs (squareStencil j) F)).eigenvalues i < 0}.ncard =
      {i | (dominantExtendedLowerMatrix_isHermitian γ₁ γ₂ u F G).eigenvalues i < 0}.ncard)
    (hUnonzero : ∀ i, (finiteStencilMatrix_isHermitian γ₁ γ₂ l F
        (fun j => reachedStencilOutputs (squareStencil j) F)).eigenvalues i ≠ 0)
    (hLnonzero : ∀ i, (dominantExtendedLowerMatrix_isHermitian γ₁ γ₂ u F G).eigenvalues i ≠ 0) :
    ¬ ∃ f : FormVector k, f.val ≠ 0 ∧ ZeroAxialMean f.val ∧
      ∀ v, weakForm tensor.field v f = ((Real.pi^2*e : ℝ) : ℂ)*inner ℂ v.val f.val :=
  not_exists_meanZero_weakFibre_of_distinct_endpoint_inertia k γ₁ γ₂ l u e
    hk₀ hk₁ hk₂ he F G hF hG (dominantRetainedOutputs F G)
    (dominantRetainedOutputs_retained hFG) hcount hUnonzero hLnonzero

end PeriodicAcoustic.Class52
