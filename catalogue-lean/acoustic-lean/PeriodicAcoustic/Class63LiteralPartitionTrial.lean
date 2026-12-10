import PeriodicAcoustic.Class63FiniteLiftPartitionBlocks
import PeriodicAcoustic.Class63FiniteLiftSchurSection
import PeriodicAcoustic.Class63LiteralLiftQuadraticComparison

/-! A positive trial of the literal section from its two block estimates. -/

noncomputable section

open scoped InnerProductSpace

namespace PeriodicAcoustic.Class63

open Class59

set_option maxRecDepth 2400 in
set_option maxHeartbeats 650000 in
theorem exists_uniform_literalSection_of_core_exterior_gap
    {U : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (F E S : Finset TransverseIndex)
    (hFS : F ⊆ S) (hES : E ⊆ S) (hFE : Disjoint F E) (hCover : F ∪ E = S)
    (i : Fin 7) (e : ℝ)
    (Q : FiniteLiftRows F →L[ℂ] FiniteLiftRows E)
    (hQ : (finiteLiftOperator E (windowRow i) e).comp Q = (finiteLiftCrossPotential F E).adjoint)
    (J : U →ₗ[ℂ] FiniteLiftRows F) (hJ : Function.Injective J)
    (δ q : ℝ) (hδ : 0 < δ) (hq : ‖Q‖ ≤ q)
    (hDim : Module.finrank ℂ U = Module.finrank ℂ (FiniteCoreRows F))
    (hCore : ∀ u, δ*‖J u‖^2 ≤ (inner ℂ (J u)
      (finiteLiftOperator F (windowRow i) e (J u)-finiteLiftCrossPotential F E (Q (J u)))).re)
    (hExt : ∀ u : FiniteCoreRows E, δ*‖finiteLiftAntiDiagonal E u‖^2 ≤
      (inner ℂ (finiteLiftAntiDiagonal E u)
        (finiteLiftOperator E (windowRow i) e (finiteLiftAntiDiagonal E u))).re) :
    ∃ P : Submodule ℂ (FiniteCoreRows S × FiniteCoreRows S),
      Module.finrank ℂ P = Module.finrank ℂ (FiniteCoreRows S) ∧
      ∀ u : P, liftSchurUniformGap δ q*(‖u.val.1‖^2+‖u.val.2‖^2) ≤
        -2*(inner ℂ u.val.2 (finiteCenteredCore S i e u.val.1)).re -
          (1/2 : ℝ)*(‖literalFiniteRight S u.val.1‖^2+‖(literalFiniteLeft S).adjoint u.val.2‖^2) := by
  let A := finiteLiftOperator F (windowRow i) e
  let C := finiteLiftCrossPotential F E
  let D := finiteLiftOperator E (windowRow i) e
  let W₀ := finiteRowsPartitionEquiv (ι := LiftRow) F E S hFS hES hFE hCover
  let W := W₀.trans (finiteLiftCopyEquiv S)
  have hD : IsSelfAdjoint D := finiteLiftOperator_adjoint E i e
  have hDimFull : Module.finrank ℂ U+Module.finrank ℂ (FiniteCoreRows E) =
      Module.finrank ℂ (FiniteCoreRows S) := by
    rw [hDim]
    exact finiteCoreRows_finrank_partition F E S hFS hES hFE hCover
  have hNorm (w : FiniteLiftRows F × FiniteLiftRows E) :
      ‖(W w).1‖^2+‖(W w).2‖^2 = ‖w.1‖^2+‖w.2‖^2 :=
    finiteLiftPartition_copy_norm F E S hFS hES hFE hCover w
  have hForm (w : FiniteLiftRows F × FiniteLiftRows E) :
      (inner ℂ w.1 (A w.1+C w.2)).re+(inner ℂ w.2 (C.adjoint w.1+D w.2)).re =
        2*(inner ℂ (W w).2 ((-finiteCenteredCore S i e) (W w).1)).re-
          (1/2 : ℝ)*(‖literalFiniteRight S (W w).1‖^2+‖(literalFiniteLeft S).adjoint (W w).2‖^2) := by
    have hW : W w = finiteLiftCopyEquiv S (W₀ w) := rfl
    rw [hW]
    calc
      _ = (inner ℂ (W₀ w) (finiteLiftOperator S (windowRow i) e (W₀ w))).re :=
        (finiteLiftPartition_quadratic F E S hFS hES hFE hCover (windowRow i) e w).symm
      _ = _ := finiteLiftOperator_signedSectionQuadratic S i e (W₀ w)
  obtain ⟨P,hP,hPos⟩ := exists_uniform_positiveLiftSection A C D Q hD hQ J
    (finiteLiftAntiDiagonal E) hJ (finiteLiftAntiDiagonal_injective E) W
    (-finiteCenteredCore S i e) (literalFiniteLeft S) (literalFiniteRight S) δ q
    hδ hq hDimFull hCore hExt hNorm hForm
  refine ⟨P,hP,fun u => ?_⟩
  simpa only [_root_.neg_apply,inner_neg_right,Complex.neg_re,mul_neg,neg_mul] using hPos u

end PeriodicAcoustic.Class63
