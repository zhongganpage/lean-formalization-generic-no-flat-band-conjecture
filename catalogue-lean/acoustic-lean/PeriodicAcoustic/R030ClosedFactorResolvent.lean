import PeriodicAcoustic.R030WeightedAdjoint
import PeriodicAcoustic.CoerciveInverse
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Construct the weak resolvent on a closed first-order graph. -/

noncomputable section

open scoped InnerProductSpace

namespace PeriodicAcoustic.Remark030

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

private def factorGraphHilbert (P : H →ₗ.[ℂ] K) : Submodule ℂ (WithLp 2 (H × K)) :=
  P.graph.comap (WithLp.prodContinuousLinearEquiv 2 ℂ H K).toLinearEquiv.toLinearMap

private theorem isClosed_factorGraphHilbert (P : H →ₗ.[ℂ] K)
    (hClosed : IsClosed (P.graph : Set (H × K))) :
    IsClosed (factorGraphHilbert P : Set (WithLp 2 (H × K))) :=
  hClosed.preimage (WithLp.prodContinuousLinearEquiv 2 ℂ H K).continuous

private def factorGraphValue (P : H →ₗ.[ℂ] K) : factorGraphHilbert P →L[ℂ] H :=
  (WithLp.fstL 2 ℂ H K).comp (factorGraphHilbert P).subtypeL

private def factorGraphDerivative (P : H →ₗ.[ℂ] K) : factorGraphHilbert P →L[ℂ] K :=
  (WithLp.sndL 2 ℂ H K).comp (factorGraphHilbert P).subtypeL

private theorem factorGraph_rep (P : H →ₗ.[ℂ] K) (z : factorGraphHilbert P) :
    ∃ u : P.domain, (u : H) = factorGraphValue P z ∧ P u = factorGraphDerivative P z :=
  (LinearPMap.mem_graph_iff P).mp z.property

private def factorGraph_mk (P : H →ₗ.[ℂ] K) (u : P.domain) : factorGraphHilbert P :=
  ⟨WithLp.toLp 2 ((u : H), P u), (LinearPMap.mem_graph_iff P).mpr ⟨u,rfl,rfl⟩⟩

private theorem factorGraph_norm_sq (P : H →ₗ.[ℂ] K) (z : factorGraphHilbert P) :
    ‖z‖ ^ 2 = ‖factorGraphValue P z‖ ^ 2 + ‖factorGraphDerivative P z‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 z.val

variable [CompleteSpace H] [CompleteSpace K]

/-- Positive weight and closedness of the first-order graph suffice for
a weak resolvent with the actual first-order derivative in its equation. -/
theorem closed_weightedFactor_weak_resolvent (P : H →ₗ.[ℂ] K)
    (hClosed : IsClosed (P.graph : Set (H × K)))
    (Q : K →L[ℂ] K) {c : ℝ} (hc : 0 < c)
    (hQ : ∀ v, c * ‖v‖ ^ 2 ≤ (inner ℂ v (Q v)).re) :
    ∃ R : H →L[ℂ] H, ∀ f : H, ∃ u : P.domain, (u : H) = R f ∧
      ∀ v : P.domain, inner ℂ (v : H) (u : H) + inner ℂ (P v) (Q (P u)) = inner ℂ (v : H) f := by
  let : CompleteSpace (factorGraphHilbert P) := (isClosed_factorGraphHilbert P hClosed).completeSpace_coe
  let A := factorGraphValue P
  let B := factorGraphDerivative P
  let T : factorGraphHilbert P →L[ℂ] factorGraphHilbert P :=
    A.adjoint.comp A + B.adjoint.comp (Q.comp B)
  have hform (v u : factorGraphHilbert P) : inner ℂ v (T u) =
      inner ℂ (A v) (A u) + inner ℂ (B v) (Q (B u)) := by
    simp [T, inner_add_right, ContinuousLinearMap.adjoint_inner_right]
  have hT : ComplexCoercive T (min 1 c) := by
    intro v
    have hr : (inner ℂ (A v) (A v)).re = ‖A v‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) (A v)).symm
    rw [hform, Complex.add_re, factorGraph_norm_sq, mul_add, hr]
    apply add_le_add
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans_eq (one_mul _)
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans (hQ _)
  let invT := (hT.equiv (lt_min zero_lt_one hc)).symm
  let R := A.comp (invT.toContinuousLinearMap.comp A.adjoint)
  refine ⟨R,?_⟩
  intro f
  let z := invT (A.adjoint f)
  obtain ⟨u, hu, hdu⟩ := factorGraph_rep P z
  refine ⟨u,hu,?_⟩
  intro v
  have hz : T z = A.adjoint f := (hT.equiv (lt_min zero_lt_one hc)).apply_symm_apply _
  have h := hform (factorGraph_mk P v) z
  rw [hz, ContinuousLinearMap.adjoint_inner_right] at h
  change inner ℂ (v : H) f = inner ℂ (v : H) (factorGraphValue P z) +
    inner ℂ (P v) (Q (factorGraphDerivative P z)) at h
  simpa only [← hu, ← hdu] using h.symm

/-- The self-adjoint graph of the weighted product exists for every densely
defined closed first-order map and every uniformly positive bounded weight. -/
theorem exists_closed_weightedFactor_selfAdjoint (P : H →ₗ.[ℂ] K)
    (hClosed : IsClosed (P.graph : Set (H × K))) (hDense : Dense (P.domain : Set H))
    (Q : K →L[ℂ] K) (hSym : Q.toLinearMap.IsSymmetric) {c : ℝ} (hc : 0 < c)
    (hQ : ∀ v, c * ‖v‖ ^ 2 ≤ (inner ℂ v (Q v)).re) :
    ∃ L : H →ₗ.[ℂ] H, IsSelfAdjoint L ∧
      ∀ x y : H, (x,y) ∈ L.graph ↔ ∃ u : P.domain, (u : H) = x ∧
        ∃ hq : Q (P u) ∈ P.adjoint.domain, P.adjoint ⟨Q (P u),hq⟩ = y := by
  obtain ⟨R,hSolve⟩ := closed_weightedFactor_weak_resolvent P hClosed Q hc hQ
  obtain ⟨hi,hAdj⟩ := weightedFactor_selfAdjoint_of_weak_resolvent P hDense Q hSym R hSolve
  refine ⟨shiftedInversePMap R hi,hAdj,?_⟩
  exact weightedFactor_graph_iff P hDense Q (fun v => (mul_nonneg hc.le (sq_nonneg _)).trans (hQ v))
    R hi hSolve

end PeriodicAcoustic.Remark030
