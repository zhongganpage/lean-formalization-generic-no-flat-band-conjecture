import PeriodicAcoustic.Class65RemovedCenterFourier
import PeriodicAcoustic.Class62HorizontalMass

/-! The two removed terms on vertical Fourier fibers, with the exact
horizontal inner products of the actual physical rows. -/

noncomputable section

open Matrix UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix

namespace PeriodicAcoustic.Class65.DetuningRegime

open Class59 Class62

variable (p : DetuningRegime)

def oppositeForwardOperator : ReflectedBlocks (Fin 4) →L[ℂ] ReflectedBlocks (Fin 4) :=
  transverseMaterialForward 4 (blockCLM p.oppositeForward)

private theorem forwardOperator_adjointBlock (A : RetainedMatrix) :
    (blockCLM A).adjoint = blockCLM Aᴴ := by
  change star (blockCLM A) = _
  rw [← map_star]
  rfl

theorem oppositeFourierOperator_eq_forward_add_adjoint :
    p.oppositeFourierOperator = p.oppositeForwardOperator + p.oppositeForwardOperator.adjoint := by
  apply ContinuousLinearMap.ext
  intro u
  apply lp.ext
  funext m
  rw [p.oppositeFourierOperator_apply]
  simp only [oppositeForwardOperator, transverseMaterialForward,
    _root_.add_apply, lp.coeFn_add, Pi.add_apply,
    transverseBlockShift_apply, transverseBlockShift_adjoint_apply, forwardOperator_adjointBlock]

theorem physicalRemovedCenter_eq_forward (u : formGraph 0) :
    p.physicalRemovedCenter u = 2 *
      (inner ℂ (retainedPhysicalFourier (formGraphValue 0 u))
        (p.oppositeForwardOperator (retainedPhysicalFourier (formGraphValue 0 u)))).re := by
  rw [p.physicalRemovedCenter_eq_fourier, p.oppositeFourierOperator_eq_forward_add_adjoint,
    _root_.add_apply, inner_add_right, ContinuousLinearMap.adjoint_inner_right]
  let v := retainedPhysicalFourier (formGraphValue 0 u)
  change (inner ℂ v (p.oppositeForwardOperator v) +
    inner ℂ (p.oppositeForwardOperator v) v).re = _
  rw [← inner_conj_symm (𝕜 := ℂ) v (p.oppositeForwardOperator v), Complex.add_re, Complex.conj_re]
  ring

set_option maxHeartbeats 900000 in
theorem oppositeForwardOperator_physical_apply (f : CellL2) (m : TransverseMode) (i : RetainedRow) :
    p.oppositeForwardOperator (retainedPhysicalFourier f) m i =
      p.oppositeShiftCoefficient (retainedLabel i) *
        mFourierCoeff f (Fin.cons (retainedLabel i-2) (m-resonantShift 4)) := by
  simp only [oppositeForwardOperator, transverseMaterialForward, transverseBlockShift_apply,
    euclideanBlock_apply, retainedPhysicalFourier, physicalAxialBlockFourier_apply]
  obtain ⟨i,s⟩ := i
  fin_cases i <;> cases s <;>
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_four,
      oppositeForward, oppositeShiftCoefficient, retainedLabel, reflectedRow]
private theorem fourierIndex_of_verticalHorizontal (n r m : ℤ) :
    Fin.cons n (verticalHorizontalEquiv (r,m)) = Class49.g n m r := by
  funext j
  fin_cases j <;> rfl

private theorem fourierIndex_of_verticalHorizontal_sub_vertical (n r m : ℤ) :
    Fin.cons n (verticalHorizontalEquiv (r,m)-resonantShift 4) = Class49.g n m (r-1) := by
  funext j
  fin_cases j <;> simp [verticalHorizontalEquiv, resonantShift, Class49.g,
    Matrix.cons_val_two]

private theorem forwardCoordinate_inner_eq_horizontal (f : CellL2) (i : RetainedRow) :
    inner ℂ (transverseCoordinate i (retainedPhysicalFourier f))
      (transverseCoordinate i (p.oppositeForwardOperator (retainedPhysicalFourier f))) =
      ∑' r : ℤ, inner ℂ (horizontalFourierRow f (retainedLabel i) r)
        (p.oppositeShiftCoefficient (retainedLabel i) • horizontalFourierRow f (retainedLabel i-2) (r-1)) := by
  let v := retainedPhysicalFourier f
  let a := transverseCoordinate i v
  let b := transverseCoordinate i (p.oppositeForwardOperator v)
  change inner ℂ a b = _
  rw [lp.inner_eq_tsum, ← verticalHorizontalEquiv.tsum_eq (fun m => inner ℂ (a m) (b m))]
  have hSummable : Summable (fun p : ℤ × ℤ => inner ℂ (a (verticalHorizontalEquiv p))
      (b (verticalHorizontalEquiv p))) :=
    (lp.summable_inner (𝕜 := ℂ) a b).comp_injective verticalHorizontalEquiv.injective
  rw [hSummable.tsum_prod]
  apply tsum_congr
  intro r
  rw [lp.inner_eq_tsum]
  apply tsum_congr
  intro m
  simp only [a, b, v, transverseCoordinate_apply]
  rw [p.oppositeForwardOperator_physical_apply]
  simp only [retainedPhysicalFourier, physicalAxialBlockFourier_apply,
    fourierIndex_of_verticalHorizontal, fourierIndex_of_verticalHorizontal_sub_vertical,
    horizontalFourierRow_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, retainedLabel]

/-- The exact two upward links account for the full Hermitian removed
contribution after summation over vertical layers. -/
theorem physicalRemovedCenter_eq_horizontal (u : formGraph 0) :
    p.physicalRemovedCenter u =
      2 * (∑ n ∈ ({0,1} : Finset ℤ), ∑' r : ℤ,
        inner ℂ (horizontalFourierRow (formGraphValue 0 u) n r)
          (p.oppositeShiftCoefficient n • horizontalFourierRow (formGraphValue 0 u) (n-2) (r-1))).re := by
  rw [p.physicalRemovedCenter_eq_forward, transverseBlock_inner_eq_physicalRows]
  have hRow (i : RetainedRow) :
      inner ℂ (transversePhysicalRow i (retainedPhysicalFourier (formGraphValue 0 u)))
        (transversePhysicalRow i
          (p.oppositeForwardOperator (retainedPhysicalFourier (formGraphValue 0 u)))) =
        ∑' r : ℤ, inner ℂ (horizontalFourierRow (formGraphValue 0 u) (retainedLabel i) r)
          (p.oppositeShiftCoefficient (retainedLabel i) •
            horizontalFourierRow (formGraphValue 0 u) (retainedLabel i-2) (r-1)) := by
    simp only [transversePhysicalRow, LinearIsometryEquiv.inner_map_map]
    exact p.forwardCoordinate_inner_eq_horizontal _ i
  simp only [hRow]
  congr 2
  let f := formGraphValue 0 u
  let T (n : ℤ) := ∑' r : ℤ, inner ℂ (horizontalFourierRow f n r)
    (p.oppositeShiftCoefficient n • horizontalFourierRow f (n-2) (r-1))
  change (∑ i : RetainedRow, T (retainedLabel i)) = ∑ n ∈ ({0,1} : Finset ℤ), T n
  have hneg3 : T (-3) = 0 := by norm_num [T, oppositeShiftCoefficient]
  have hneg2 : T (-2) = 0 := by norm_num [T, oppositeShiftCoefficient]
  have hneg4 : T (-4) = 0 := by norm_num [T, oppositeShiftCoefficient]
  have hpos3 : T 3 = 0 := by norm_num [T, oppositeShiftCoefficient]
  have hneg1 : T (-1) = 0 := by norm_num [T, oppositeShiftCoefficient]
  have hpos2 : T 2 = 0 := by norm_num [T, oppositeShiftCoefficient]
  norm_num [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_four,
    Finset.sum_insert, retainedLabel, reflectedRow, hneg3, hneg2, hneg4, hpos3, hneg1, hpos2]
end PeriodicAcoustic.Class65.DetuningRegime
