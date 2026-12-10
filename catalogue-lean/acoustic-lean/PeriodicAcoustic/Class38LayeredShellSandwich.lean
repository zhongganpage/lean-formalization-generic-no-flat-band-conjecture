import PeriodicAcoustic.Class37LayeredCoefficientModel
import PeriodicAcoustic.Class37LayeredChannelRestriction
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! The layered bridge estimate in the actual coefficient equation.
The diagonal kinetic operator is unbounded. Its cross pairing is
justified by Parseval and the two residual equations. -/

noncomputable section

open Set MeasureTheory
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class38

open Class37
attribute [local instance] circleHaarMeasureSpace

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A residual row for a real kinetic diagonal and a bounded lower
order operator. Its spectral radius is centered at E. -/
def DiagonalResidualRow (b : HilbertBasis ι ℂ H) (d : ι → ℝ)
    (W : H →L[ℂ] H) (E : ℝ) (u f : H) : Prop :=
  ∀ i, ((d i-E : ℝ) : ℂ)*b.repr u i + b.repr (W u) i = b.repr f i

/-- Parseval justifies symmetry of the common diagonal cross pairing
as soon as both residual rows have an L² right hand side. -/
theorem diagonalResidualRow_inner_eq (b : HilbertBasis ι ℂ H) (d : ι → ℝ)
    (W Z : H →L[ℂ] H) (E : ℝ) {u v f g : H}
    (hu : DiagonalResidualRow b d W E u f) (hv : DiagonalResidualRow b d Z E v g) :
    inner ℂ u (g-Z v) = inner ℂ (f-W u) v := by
  let x := f-W u
  let y := g-Z v
  have hx (i : ι) : b.repr x i = ((d i-E : ℝ) : ℂ)*b.repr u i := by
    have h := hu i
    simp only [x,map_sub,lp.coeFn_sub,Pi.sub_apply]
    linear_combination -h
  have hy (i : ι) : b.repr y i = ((d i-E : ℝ) : ℂ)*b.repr v i := by
    have h := hv i
    simp only [y,map_sub,lp.coeFn_sub,Pi.sub_apply]
    linear_combination -h
  change inner ℂ u y = inner ℂ x v
  rw [← b.tsum_inner_mul_inner u y,← b.tsum_inner_mul_inner x v]
  apply tsum_congr
  intro i
  rw [← inner_conj_symm u (b i),← inner_conj_symm x (b i)]
  rw [← b.repr_apply_apply,← b.repr_apply_apply,← b.repr_apply_apply,← b.repr_apply_apply,hx,hy]
  simp only [map_mul,Complex.conj_ofReal]
  ring

/-- Cross pairing identity for a common real diagonal and two values
of the real affine potential parameter. -/
theorem diagonalResidualRow_affine_cross
    (b : HilbertBasis ι ℂ H) (d : ι → ℝ) (V U : H →L[ℂ] H)
    (hV : V.toLinearMap.IsSymmetric) (hU : U.toLinearMap.IsSymmetric)
    (E s t : ℝ) {u v f g : H}
    (hu : DiagonalResidualRow b d (V+(s : ℂ) • U) E u f)
    (hv : DiagonalResidualRow b d (V+(t : ℂ) • U) E v g) :
    ((t-s : ℝ) : ℂ)*inner ℂ u (U v) = inner ℂ u g-inner ℂ f v := by
  have h := diagonalResidualRow_inner_eq b d _ _ E hu hv
  have hVs : inner ℂ (V u) v = inner ℂ u (V v) := hV u v
  have hUs : inner ℂ (U u) v = inner ℂ u (U v) := hU u v
  simp only [add_apply,smul_apply,inner_sub_right,inner_sub_left,
    inner_add_right,inner_add_left,inner_smul_right,inner_smul_left,Complex.conj_ofReal,hVs,hUs] at h
  push_cast
  linear_combination -h

/-- If both residual rows are within L, the mixed potential pairing is
small at distinct values of the affine parameter. -/
theorem diagonalResidualRow_affine_cross_norm_le
    (b : HilbertBasis ι ℂ H) (d : ι → ℝ) (V U : H →L[ℂ] H)
    (hV : V.toLinearMap.IsSymmetric) (hU : U.toLinearMap.IsSymmetric)
    (E s t : ℝ) {L : ℝ} (_hL : 0 ≤ L) (hst : s ≠ t) {u v f g : H}
    (hu : DiagonalResidualRow b d (V+(s : ℂ) • U) E u f)
    (hv : DiagonalResidualRow b d (V+(t : ℂ) • U) E v g)
    (hf : ‖f‖ ≤ L*‖u‖) (hg : ‖g‖ ≤ L*‖v‖) :
    ‖inner ℂ u (U v)‖ ≤ (2*L/|t-s|)*(‖u‖*‖v‖) := by
  have hδ : 0 < |t-s| := abs_pos.mpr (sub_ne_zero.mpr hst.symm)
  have he := congrArg norm (diagonalResidualRow_affine_cross b d V U hV hU E s t hu hv)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs] at he
  have hnorm : |t-s| * ‖inner ℂ u (U v)‖ ≤ 2*L*(‖u‖*‖v‖) := by
    rw [he]
    calc
      _ ≤ ‖inner ℂ u g‖+‖inner ℂ f v‖ := norm_sub_le _ _
      _ ≤ ‖u‖*‖g‖+‖f‖*‖v‖ := add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
      _ ≤ ‖u‖*(L*‖v‖)+(L*‖u‖)*‖v‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hg (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hf (norm_nonneg _))
      _ = _ := by ring
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hδ).mpr (by rwa [mul_comm _ |t-s|])

/-- Compression of the mixing potential between two shell subspaces.
The only spectral input is the same-energy L² residual bound for all
vectors in each subspace. -/
theorem norm_affineShellSandwich_le
    (b : HilbertBasis ι ℂ H) (d : ι → ℝ) (V U : H →L[ℂ] H)
    (hV : V.toLinearMap.IsSymmetric) (hU : U.toLinearMap.IsSymmetric)
    (E s t : ℝ) {L : ℝ} (hL : 0 ≤ L) (hst : s ≠ t)
    (K J : Submodule ℂ H) [K.HasOrthogonalProjection] [J.HasOrthogonalProjection]
    (hK : ∀ u ∈ K, ∃ f, DiagonalResidualRow b d (V+(s : ℂ) • U) E u f ∧ ‖f‖ ≤ L*‖u‖)
    (hJ : ∀ v ∈ J, ∃ g, DiagonalResidualRow b d (V+(t : ℂ) • U) E v g ∧ ‖g‖ ≤ L*‖v‖) :
    ‖K.starProjection.comp (U.comp J.starProjection)‖ ≤ 2*L/|t-s| := by
  have hC : 0 ≤ 2*L/|t-s| := by positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  let v := J.starProjection x
  let u := K.starProjection (U v)
  change ‖u‖ ≤ (2*L/|t-s|)*‖x‖
  by_cases hzero : u = 0
  · rw [hzero,norm_zero]
    positivity
  have hku : u ∈ K := K.starProjection_apply_mem _
  have hjv : v ∈ J := J.starProjection_apply_mem _
  obtain ⟨f,hf,hfn⟩ := hK u hku
  obtain ⟨g,hg,hgn⟩ := hJ v hjv
  have hi : inner ℂ u (U v) = inner ℂ u u := by
    have h := K.inner_starProjection_left_eq_right u (U v)
    rw [K.starProjection_mem_subspace_eq_self ⟨u,hku⟩] at h
    exact h
  have hp := diagonalResidualRow_affine_cross_norm_le b d V U hV hU E s t hL hst hf hg hfn hgn
  have hp' : ‖u‖^2 ≤ (2*L/|t-s|)*(‖u‖*‖v‖) := by
    simp only [hi,inner_self_eq_norm_sq_to_K,norm_pow] at hp
    change ‖(‖u‖ : ℂ)‖^2 ≤ _ at hp
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg u)] using hp
  have hb : ‖u‖ ≤ (2*L/|t-s|)*‖v‖ := by
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hzero)
    calc
      _ = ‖u‖^2 := by ring
      _ ≤ _ := hp'
      _ = _ := by ring
  exact hb.trans (mul_le_mul_of_nonneg_left (J.norm_starProjection_apply_le x) hC)

/-- The source optical-circle bridge bound, with parameters h² and h'²
and actual real multiplication potentials. -/
theorem norm_layeredCircleShellSandwich_le
    (ν η E h h' : ℝ) {L : ℝ} (hL : 0 ≤ L) (hh : h^2 ≠ h'^2)
    (V A : UnitAddCircle → ℝ) (hV : Continuous V) (hA : Continuous A)
    (K J : Submodule ℂ LayeredCircleL2) [K.HasOrthogonalProjection] [J.HasOrthogonalProjection]
    (hK : ∀ u ∈ K, ∃ f, DiagonalResidualRow fourierBasis (layeredFreeKinetic (2*Real.pi) ν η)
        (layeredCirclePotential V hV+((h^2 : ℝ) : ℂ) • layeredCirclePotential A hA) E u f ∧ ‖f‖ ≤ L*‖u‖)
    (hJ : ∀ v ∈ J, ∃ g, DiagonalResidualRow fourierBasis (layeredFreeKinetic (2*Real.pi) ν η)
        (layeredCirclePotential V hV+((h'^2 : ℝ) : ℂ) • layeredCirclePotential A hA) E v g ∧ ‖g‖ ≤ L*‖v‖) :
    ‖K.starProjection.comp ((layeredCirclePotential A hA).comp J.starProjection)‖ ≤
      2*L/|h'^2-h^2| :=
  norm_affineShellSandwich_le fourierBasis (layeredFreeKinetic (2*Real.pi) ν η)
    (layeredCirclePotential V hV) (layeredCirclePotential A hA) (layeredCirclePotential_symmetric V hV)
    (layeredCirclePotential_symmetric A hA) E (h^2) (h'^2) hL hh K J hK hJ

end PeriodicAcoustic.Class38

