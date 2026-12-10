import PeriodicAcoustic.Class53FiniteFourierReconstruction
import PeriodicAcoustic.Class53WienerApproximation

/-! A canonical finite orientation of all nonzero residual Fourier
pairs, with exact reconstruction and exact Wiener budget. -/

noncomputable section

open UnitAddTorus Matrix
open scoped BigOperators ComplexConjugate Matrix Matrix.Norms.L2Operator

namespace PeriodicAcoustic.Class53

attribute [local instance] circleHaarMeasureSpace

/-- The first nonzero coordinate in the physical ordering is positive. -/
def PositiveResidualFrequency (r : Index) : Prop :=
  0 < r 0 ∨ r 0 = 0 ∧ (0 < r 1 ∨ r 1 = 0 ∧ 0 < r 2)

private theorem positiveResidualFrequency_ne_zero {r : Index} (h : PositiveResidualFrequency r) :
    r ≠ 0 := by
  rintro rfl
  simp [PositiveResidualFrequency] at h

private theorem positiveResidualFrequency_neg_iff {r : Index} (hr : r ≠ 0) :
    PositiveResidualFrequency (-r) ↔ ¬ PositiveResidualFrequency r := by
  have h : ¬ (r 0 = 0 ∧ r 1 = 0 ∧ r 2 = 0) := by
    rintro ⟨h0,h1,h2⟩
    apply hr
    funext i
    fin_cases i <;> assumption
  simp only [PositiveResidualFrequency, Pi.neg_apply]
  omega

/-- Actual Fourier support, with zero included even if its coefficient
vanishes. Zero coefficients at repeated nonzero offsets are discarded. -/
def consolidatedMatrixSupport (L : MatrixStencil) : Finset Index := by
  classical
  exact insert 0 ((matrixStencilOffsetSet L).filter fun r =>
    matrixFourierCoefficient (matrixStencilValue L) r ≠ 0)

theorem mem_consolidatedMatrixSupport (L : MatrixStencil) (r : Index) :
    r ∈ consolidatedMatrixSupport L ↔
      r = 0 ∨ matrixFourierCoefficient (matrixStencilValue L) r ≠ 0 := by
  classical
  simp only [consolidatedMatrixSupport, Finset.mem_insert, Finset.mem_filter]
  refine or_congr_right ?_
  refine ⟨And.right, fun hr => ⟨?_,hr⟩⟩
  by_contra h
  exact hr (matrixFourierCoefficient_stencil_zero L r (fun hm => h (List.mem_toFinset.mpr hm)))

/-- The finite list of one representative per nonzero conjugate pair. -/
def orientedResidualFrequencies (L : MatrixStencil) : Finset Index := by
  classical
  exact (consolidatedMatrixSupport L).filter PositiveResidualFrequency

theorem orientedResidualFrequency_coeff_ne_zero (L : MatrixStencil) {r : Index}
    (hr : r ∈ orientedResidualFrequencies L) :
    matrixFourierCoefficient (matrixStencilValue L) r ≠ 0 := by
  classical
  have h := Finset.mem_filter.mp hr
  exact ((mem_consolidatedMatrixSupport L r).mp h.1).resolve_left
    (positiveResidualFrequency_ne_zero h.2)

private theorem consolidatedMatrixSupport_neg (L : MatrixStencil)
    (hL : ∀ x, (matrixStencilValue L x).IsHermitian) (r : Index) :
    -r ∈ consolidatedMatrixSupport L ↔ r ∈ consolidatedMatrixSupport L := by
  rw [mem_consolidatedMatrixSupport, mem_consolidatedMatrixSupport,
    matrixFourierCoefficient_neg_eq_adjoint L hL]
  rw [neg_eq_zero]
  refine or_congr_right ?_
  constructor
  · intro h hZero
    exact h (by rw [hZero, Matrix.conjTranspose_zero])
  · intro h hZero
    have hAdj := congrArg Matrix.conjTranspose hZero
    rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero] at hAdj
    exact h hAdj

private theorem orientedResidualFrequencies_disjoint (L : MatrixStencil) :
    Disjoint (orientedResidualFrequencies L) ((orientedResidualFrequencies L).image Neg.neg) := by
  classical
  apply Finset.disjoint_left.mpr
  intro r hr hn
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hn
  have hS := (Finset.mem_filter.mp hs).2
  have hR := (Finset.mem_filter.mp hr).2
  exact (positiveResidualFrequency_neg_iff (positiveResidualFrequency_ne_zero hS)).mp hR hS

private theorem zero_not_mem_orientedResidual_union (L : MatrixStencil) :
    (0 : Index) ∉ orientedResidualFrequencies L ∪ (orientedResidualFrequencies L).image Neg.neg := by
  classical
  intro h
  rcases Finset.mem_union.mp h with hp | hn
  · exact positiveResidualFrequency_ne_zero (Finset.mem_filter.mp hp).2 rfl
  · obtain ⟨r,hr,hn0⟩ := Finset.mem_image.mp hn
    exact positiveResidualFrequency_ne_zero (Finset.mem_filter.mp hr).2 (neg_eq_zero.mp hn0)

theorem consolidatedMatrixSupport_eq_oriented_pairs (L : MatrixStencil)
    (hL : ∀ x, (matrixStencilValue L x).IsHermitian) :
    consolidatedMatrixSupport L =
      insert 0 (orientedResidualFrequencies L ∪ (orientedResidualFrequencies L).image Neg.neg) := by
  classical
  apply Finset.ext
  intro r
  rw [Finset.mem_insert, Finset.mem_union]
  constructor
  · intro hr
    by_cases hz : r = 0
    · exact Or.inl hz
    by_cases hp : PositiveResidualFrequency r
    · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hr,hp⟩))
    · apply Or.inr
      apply Or.inr
      exact Finset.mem_image.mpr ⟨-r, Finset.mem_filter.mpr
        ⟨(consolidatedMatrixSupport_neg L hL r).mpr hr, (positiveResidualFrequency_neg_iff hz).mpr hp⟩,
        neg_neg r⟩
  · rintro (rfl | hp | hn)
    · exact (mem_consolidatedMatrixSupport L 0).mpr (Or.inl rfl)
    · exact (Finset.mem_filter.mp hp).1
    · obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hn
      exact (consolidatedMatrixSupport_neg L hL s).mpr (Finset.mem_filter.mp hs).1

private theorem sum_over_residual_pairs {G : Type*} [AddCommMonoid G] (L : MatrixStencil)
    (hL : ∀ x, (matrixStencilValue L x).IsHermitian) (F : Index → G) :
    (∑ r ∈ consolidatedMatrixSupport L, F r) =
      F 0+∑ r ∈ orientedResidualFrequencies L, (F r+F (-r)) := by
  classical
  rw [consolidatedMatrixSupport_eq_oriented_pairs L hL, Finset.sum_insert
    (zero_not_mem_orientedResidual_union L), Finset.sum_union (orientedResidualFrequencies_disjoint L),
    Finset.sum_image (fun _ _ _ _ h => neg_inj.mp h), Finset.sum_add_distrib]

private theorem matrixStencilValue_eq_consolidatedSupport (L : MatrixStencil) (x : Cell) :
    matrixStencilValue L x =
      ∑ r ∈ consolidatedMatrixSupport L, mFourier r x • matrixFourierCoefficient (matrixStencilValue L) r := by
  classical
  let S := matrixStencilOffsetSet L ∪ consolidatedMatrixSupport L
  rw [matrixStencilValue_eq_sum_coefficients L S Finset.subset_union_left]
  symm
  refine Finset.sum_subset (show consolidatedMatrixSupport L ⊆ S from Finset.subset_union_right) ?_
  intro r _ hr
  have h : matrixFourierCoefficient (matrixStencilValue L) r = 0 := by
    by_contra hn
    exact hr ((mem_consolidatedMatrixSupport L r).mpr (Or.inr hn))
  rw [h, smul_zero]

/-- The actual residual field is its zero coefficient plus the exact
conjugate pairs at the canonical representative frequencies. -/
theorem matrixStencilValue_eq_residual_pairs (L : MatrixStencil)
    (hL : ∀ x, (matrixStencilValue L x).IsHermitian) (x : Cell) :
    matrixStencilValue L x =
      matrixFourierCoefficient (matrixStencilValue L) 0+
        ∑ r ∈ orientedResidualFrequencies L,
          (mFourier r x • matrixFourierCoefficient (matrixStencilValue L) r+
            conj (mFourier r x) • (matrixFourierCoefficient (matrixStencilValue L) r)ᴴ) := by
  rw [matrixStencilValue_eq_consolidatedSupport, sum_over_residual_pairs L hL]
  simp only [mFourier_zero, ContinuousMap.one_apply, one_smul, mFourier_neg,
    matrixFourierCoefficient_neg_eq_adjoint L hL]

/-- The full Wiener mass counts each nonzero oriented coefficient twice
and the Hermitian zero coefficient once. -/
theorem matrixWienerMass_eq_residual_pair_budget (L : MatrixStencil)
    (hL : ∀ x, (matrixStencilValue L x).IsHermitian) :
    matrixWienerMass (matrixStencilValue L) =
      ‖matrixFourierCoefficient (matrixStencilValue L) 0‖+
        2*(∑ r ∈ orientedResidualFrequencies L, ‖matrixFourierCoefficient (matrixStencilValue L) r‖) := by
  have hZero (r : Index) (hr : r ∉ consolidatedMatrixSupport L) :
      ‖matrixFourierCoefficient (matrixStencilValue L) r‖ = 0 := by
    have hz : matrixFourierCoefficient (matrixStencilValue L) r = 0 := by
      by_contra hn
      exact hr ((mem_consolidatedMatrixSupport L r).mpr (Or.inr hn))
    rw [hz,norm_zero]
  rw [matrixWienerMass, tsum_eq_sum (s := consolidatedMatrixSupport L) hZero,
    sum_over_residual_pairs L hL]
  simp only [matrixFourierCoefficient_neg_eq_adjoint L hL, Matrix.l2_opNorm_conjTranspose,
    Finset.sum_add_distrib, two_mul]

end PeriodicAcoustic.Class53
