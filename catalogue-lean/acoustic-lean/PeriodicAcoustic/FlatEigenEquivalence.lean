import PeriodicAcoustic.WholeSpaceKernel
import PeriodicAcoustic.BlochKernelSection

/-! Exact equivalence between real flat fibre levels and point spectrum of
the periodic whole-space divergence-form realization. -/

noncomputable section

open MeasureTheory Filter UnitAddTorus

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- A flat energy yields a Euclidean eigenvector by applying the measurable
fibre kernel projections to a countable total family and choosing one
resulting nonzero section. The converse uses almost-every-phase omission. -/
theorem flat_iff_wholeSpaceOperator_eigenvalue (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) (E : ℝ) : Flat A E ↔
    ∃ x : WholeSpaceL2, x ≠ 0 ∧ (x, (E : ℂ) • x) ∈ (wholeSpaceOperator A hA a ha hell).graph := by
  constructor
  · intro hflat
    let T : Cell → CellL2 →L[ℂ] CellL2 := fun q => fibreEigenTest A hA a ha hell E (blochPhaseLift q)
    have hT : AEStronglyMeasurable T (volume : Measure Cell) :=
      (continuous_fibreEigenTest A hA a ha hell E).comp_aestronglyMeasurable
        blochPhaseLift_measurable.aestronglyMeasurable
    have hk : ∀ᵐ q : Cell ∂volume, ∃ v : CellL2, v ≠ 0 ∧ T q v = 0 :=
      Eventually.of_forall (fun q => (present_iff_fibreEigenTest A hA a ha hell E (blochPhaseLift q)).mp (hflat _))
    obtain ⟨g, hg, hker⟩ := exists_nonzero_Lp_kernel_section_of_total (volume : Measure Cell) T hT
      (mFourierBasis : Index → CellL2) mFourierBasis.dense_span hk.frequently
    exact wholeSpaceOperator_present_of_blochKernel A hA a ha hell E g hg hker
  · intro he
    by_contra hbad
    exact wholeSpaceOperator_omitted_of_bloch A hA a ha hell E (not_forall.mp hbad) he

/-- The catalogue's fibre omission criterion is equivalent to exclusion of
every Euclidean eigenvalue in the chosen energy set. -/
theorem noFlatOn_iff_wholeSpaceOperator_noEigenvalue (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) (I : Set ℝ) : NoFlatOn A I ↔ ∀ E ∈ I,
      ¬ ∃ x : WholeSpaceL2, x ≠ 0 ∧ (x, (E : ℂ) • x) ∈ (wholeSpaceOperator A hA a ha hell).graph := by
  rw [noFlatOn_iff_not_flat]
  simp only [flat_iff_wholeSpaceOperator_eigenvalue A hA a ha hell]

end PeriodicAcoustic
