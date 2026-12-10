import PeriodicAcoustic.Class44RowFourierBlock
import PeriodicAcoustic.Class44RankWeightedShell

/-! Exact Hilbert–Schmidt square of the extracted transverse block. -/

noncomputable section

open UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class44

open Class38

/-- Any finite actual source and target shells on the corresponding
padded channels see precisely the (h)-th first-coordinate Fourier
coefficient and its channel shift. -/
theorem shellHilbertSchmidtSq_rowTransverseSymbol_eq_fourierBlock
    (S T : Submodule ℂ CellL2) [FiniteDimensional ℂ S] [FiniteDimensional ℂ T]
    [T.HasOrthogonalProjection]
    (e : C(UnitAddCircle × UnitAddCircle, ℂ)) (m h : ℤ)
    (hS : ∀ u ∈ S, axialL2Projection 0 u = u ∧ firstChannelL2Projection m u = u)
    (hT : ∀ v ∈ T, axialL2Projection 0 v = v ∧ firstChannelL2Projection (m+h) v = v) :
    shellHilbertSchmidtSq S T (continuousScalarL2Mul (rowTransverseSymbol e)) =
      shellHilbertSchmidtSq S T
        ((continuousScalarL2Mul (rowLastSymbol (rowFourierCoefficient e h))).comp
          (characterL2Mul (![0,h,0] : Index))) := by
  rw [shellHilbertSchmidtSq_eq_sum_matrix S T _ (stdOrthonormalBasis ℂ T),
    shellHilbertSchmidtSq_eq_sum_matrix S T _ (stdOrthonormalBasis ℂ T)]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  let u := stdOrthonormalBasis ℂ S i
  let v := stdOrthonormalBasis ℂ T j
  obtain ⟨hua,huc⟩ := hS u u.property
  obtain ⟨hva,hvc⟩ := hT v v.property
  exact congrArg (fun c : ℂ => ‖c‖^2)
    (inner_rowTransverseSymbol_eq_fourierBlock e m h u v hua huc hva hvc)

end PeriodicAcoustic.Class44

