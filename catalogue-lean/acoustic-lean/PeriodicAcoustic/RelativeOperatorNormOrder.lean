import PeriodicAcoustic.RelativeSpectrumPerturbation
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Pointwise Euclidean operator norms and relative order for real
conductivity matrices. -/

noncomputable section

open Set
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace PeriodicAcoustic

/-- The Euclidean operator norm of the pointwise matrix `B x - A x`. -/
def coefficientDifferenceOpNorm (A B : Field) (x : Cell) : ℝ :=
  @norm (Matrix (Fin 3) (Fin 3) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm
    (fun i j => B x i j - A x i j)

/-- A uniform Euclidean operator norm bound on the coefficient change
implies relative form order, with ratio given by the ellipticity floor. -/
theorem relativeOrder_of_matrix_opNorm_bound {A B : Field} {a d : ℝ}
    (ha : 0 < a) (hd : 0 ≤ d) (hell : RealElliptic A a)
    (hbound : ∀ x, coefficientDifferenceOpNorm A B x ≤ d) :
    Inertia.RelativeOrder A B (d/a) := by
  intro x v
  let D : Matrix (Fin 3) (Fin 3) ℝ := fun i j => B x i j - A x i j
  let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 v
  let z : EuclideanSpace ℝ (Fin 3) := (EuclideanSpace.equiv (Fin 3) ℝ).symm (D.mulVec w)
  have hinner : inner ℝ w z = Inertia.matrixValue B x v - Inertia.matrixValue A x v := by
    change inner ℝ (WithLp.toLp 2 v) (WithLp.toLp 2 (D.mulVec v)) = _
    rw [EuclideanSpace.inner_toLp_toLp,star_trivial]
    change ∑ i, (∑ j, (B x i j - A x i j) * v j) * v i = _
    unfold Inertia.matrixValue
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hn : ‖w‖^2 = ∑ i, v i ^ 2 := EuclideanSpace.real_norm_sq_eq w
  have hvec : ‖z‖ ≤ d * ‖w‖ :=
    (D.l2_opNorm_mulVec w).trans (mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _))
  have hquad : |Inertia.matrixValue B x v - Inertia.matrixValue A x v| ≤
      (d/a) * Inertia.matrixValue A x v := calc
    _ = ‖inner ℝ w z‖ := by rw [hinner, Real.norm_eq_abs]
    _ ≤ ‖w‖ * ‖z‖ := norm_inner_le_norm w z
    _ ≤ ‖w‖ * (d * ‖w‖) := mul_le_mul_of_nonneg_left hvec (norm_nonneg _)
    _ = (d/a) * (a * ∑ i, v i ^ 2) := by
      rw [show ‖w‖*(d*‖w‖) = d*‖w‖^2 by ring,hn]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (hell x v) (div_nonneg hd ha.le)
  obtain ⟨hl,hu⟩ := abs_le.mp hquad
  exact ⟨by linarith only [hl],by linarith only [hu]⟩

/-- A base tensor with no flat energy on [0,M] has a common real-phase
panel for every perturbation below the stated Euclidean operator norm
radius. The gap and the panel depend only on the base tensor and window. -/
theorem exists_same_panel_of_operatorNorm_perturbation (A : Field) (hA : BoundedField A)
    (hsA : ∀ x i j, A x i j = A x j i) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) (M : ℝ) (hbase : NoFlatOn A (Icc 0 M)) :
    ∃ (P : Finset Phase) (g : ℝ), 0 < g ∧
      (∀ E ∈ Icc 0 M, ∃ k ∈ P,
        g ≤ Metric.infDist E (realOperatorSpectrum (realFibreOperator A hA a ha hell k))) ∧
      ∀ (B : Field) (_ : BoundedField B) (_ : ∀ x i j, B x i j = B x j i)
        (d : ℝ), 0 ≤ d → d < a * (g/(M+g)) →
        (∀ x, coefficientDifferenceOpNorm A B x ≤ d) →
        ∀ E ∈ Icc 0 M, ∃ k ∈ P, ¬ Present B k E := by
  obtain ⟨P,g,hg,hP⟩ := (noFlatOn_iff_finite_spectral_gap_panel_on_compact A hA hsA
    a ha hell isCompact_Icc).mp hbase
  refine ⟨P,g,hg,hP,fun B hB hsB d hd hsmall hBound => ?_⟩
  have hrel := relativeOrder_of_matrix_opNorm_bound ha hd hell hBound
  have hmargin : d/a < g/(M+g) := (div_lt_iff₀ ha).mpr (by rwa [mul_comm])
  exact finite_panel_omission_of_relative_spectral_gap A B hA hB hsA hsB
    a ha hell hg (div_nonneg hd ha.le) hrel hmargin P hP


end PeriodicAcoustic
