import PeriodicAcoustic.BlochCellDecomposition

/-! The spatial step in the Bloch transform. Pullback by lattice addition
identifies physical L² with L² of the counting-measure lattice times one cell. -/

noncomputable section

open MeasureTheory Set

namespace PeriodicAcoustic

abbrev WholeSpaceL2 := Lp ℂ 2 (volume : Measure Phase)
abbrev LatticeCellMeasure := (Measure.count : Measure Index).prod blochCellMeasure
abbrev LatticeCellL2 := Lp ℂ 2 LatticeCellMeasure

/-- Lattice addition, with the inverse taking a real point to its unique
lattice index and its half-open cell representative. -/
def blochCellEquiv : (Index × BlochCellPoint) ≃ᵐ Phase := by
  letI : StandardBorelSpace BlochCellPoint := measurableSet_halfOpenUnitCube.standardBorel
  let e := Equiv.ofBijective blochCellAddition blochCellAddition_bijective
  refine ⟨e,blochCellAddition_measurable,?_⟩
  apply (blochCellAddition_measurable.measurableEmbedding blochCellAddition_bijective.injective).measurable_comp_iff.mp
  exact (show blochCellAddition ∘ e.symm = id from funext e.apply_symm_apply) ▸ measurable_id

@[simp] theorem blochCellEquiv_apply (z : Index × BlochCellPoint) :
    blochCellEquiv z = latticeEmbedding z.1 + z.2.1 := rfl

theorem blochCellEquiv_measurePreserving : MeasurePreserving blochCellEquiv LatticeCellMeasure volume :=
  blochCellAddition_measurePreserving

theorem blochCellEquiv_symm_measurePreserving :
    MeasurePreserving blochCellEquiv.symm volume LatticeCellMeasure :=
  blochCellEquiv_measurePreserving.symm blochCellEquiv

/-- The spatial cell decomposition as a complex unitary, with the inverse
given by composing with the lattice-index/cell decomposition. -/
def wholeSpaceCellL2Equiv : WholeSpaceL2 ≃ₗᵢ[ℂ] LatticeCellL2 where
  __ := Lp.compMeasurePreservingₗᵢ ℂ blochCellEquiv blochCellEquiv_measurePreserving
  invFun := Lp.compMeasurePreserving blochCellEquiv.symm blochCellEquiv_symm_measurePreserving
  left_inv f := by
    change (Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ f)) = f
    rw [← Lp.compMeasurePreserving_comp_apply]
    simp
  right_inv g := by
    change (Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ g)) = g
    rw [← Lp.compMeasurePreserving_comp_apply]
    simp

theorem wholeSpaceCellL2Equiv_ae (f : WholeSpaceL2) :
    (wholeSpaceCellL2Equiv f : Index × BlochCellPoint → ℂ) =ᵐ[LatticeCellMeasure]
      fun z => f (latticeEmbedding z.1 + z.2.1) :=
  Lp.coeFn_compMeasurePreserving f blochCellEquiv_measurePreserving

theorem wholeSpaceCellL2Equiv_symm_ae (g : LatticeCellL2) :
    (wholeSpaceCellL2Equiv.symm g : Phase → ℂ) =ᵐ[volume] (fun y => g (blochCellEquiv.symm y)) :=
  Lp.coeFn_compMeasurePreserving g blochCellEquiv_symm_measurePreserving

/-- The representative agrees on every individual lattice translate almost
everywhere with respect to cell Lebesgue measure. -/
theorem wholeSpaceCellL2Equiv_ae_translate (f : WholeSpaceL2) (n : Index) :
    ∀ᵐ x ∂blochCellMeasure, wholeSpaceCellL2Equiv f (n,x) = f (latticeEmbedding n + x.1) :=
  Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod (wholeSpaceCellL2Equiv_ae f)) n

end PeriodicAcoustic
