import PeriodicAcoustic.Class63LiteralComparisonTrial
import PeriodicAcoustic.Class63FiniteLiftPartitionBlocks
import PeriodicAcoustic.Class63FiniteLiftSchurSection
import PeriodicAcoustic.Class63LiteralSchurCorrection
import PeriodicAcoustic.Class63LiteralPositiveLiftLimit
import PeriodicAcoustic.Class63LiteralPartitionTrial
import PeriodicAcoustic.Class63CachedLiftReplay208

/-! The lower comparison of each actual disk produces uniform
positive trials in all larger sections and excludes the original
physical pencil on the closed middle interval. -/

noncomputable section

open Matrix
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class63

open Class59

set_option maxRecDepth 2400 in
set_option maxHeartbeats 1200000 in
private theorem literalLowerComparison_trialSection (i : Fin 7)
    (e : ℝ) (he : e ∈ Set.Icc ((windowRow i).lower : ℝ) ((windowRow i).upper : ℝ))
    (δc : ℝ) (hδc : 0 < δc)
    (J : (lowerComparisonPositiveLabels i → ℂ) →ₗ[ℂ] FiniteLiftRows (transverseDisk (windowRow i)))
    (hJ : Function.Injective J)
    (hDimJ : Module.finrank ℂ (lowerComparisonPositiveLabels i → ℂ) =
      Module.finrank ℂ (FiniteCoreRows (transverseDisk (windowRow i))))
    (hTrial : ∀ u, δc*‖J u‖^2 ≤
      (inner ℂ (J u) (literalLiftComparisonOperator (windowRow i) false (J u))).re)
    (S : Finset TransverseIndex) (hS : transverseDisk (windowRow i) ⊆ S) :
    ∃ P : Submodule ℂ (FiniteCoreRows S × FiniteCoreRows S),
      Module.finrank ℂ P = Module.finrank ℂ (FiniteCoreRows S) ∧
      ∀ u : P, liftSchurUniformGap (min δc (panelExteriorDetuning i-15))
        ((windowRow i).exteriorInverseBound*15) *(‖u.val.1‖^2+‖u.val.2‖^2) ≤
        -2*(inner ℂ u.val.2 (finiteCenteredCore S i e u.val.1)).re -
          (1/2 : ℝ)*(‖literalFiniteRight S u.val.1‖^2+‖(literalFiniteLeft S).adjoint u.val.2‖^2) := by
  let r := windowRow i
  let F := transverseDisk r
  let E := finiteExteriorLabels i S
  let C := finiteLiftCrossPotential F E
  let D := finiteLiftOperator E r e
  let A := finiteLiftOperator F r e
  let δ := min δc (panelExteriorDetuning i-15)
  have hδ : 0 < δ := lt_min hδc (panelExteriorTrialGap_pos i)
  obtain ⟨V,hV,hVnorm,Q,hQ,hQnorm⟩ := exists_finiteLiftExteriorCorrection i S e he.2
  have hQeq : D.comp Q = C.adjoint := by simpa only [hV] using hQ
  have hQapply (u : FiniteLiftRows F) : Q u = V.symm (C.adjoint u) := by
    apply V.injective
    have h := congrArg (fun T : FiniteLiftRows F →L[ℂ] FiniteLiftRows E => T u) hQ
    change V (Q u) = C.adjoint u at h
    exact h.trans (V.apply_symm_apply _).symm
  have hSchur (v : FiniteLiftRows F) :
      (inner ℂ v (literalLiftComparisonOperator r false v)).re ≤
        (inner ℂ v (A v-C (Q v))).re := by
    exact literalLowerComparison_le_sectionSchur_of_correction i S e he V hVnorm Q hQapply v
  have hCore (u : lowerComparisonPositiveLabels i → ℂ) :
      δ*‖J u‖^2 ≤ (inner ℂ (J u) (A (J u)-C (Q (J u)))).re := by
    have hMargin := mul_le_mul_of_nonneg_right
      (min_le_left δc (panelExteriorDetuning i-15)) (sq_nonneg ‖J u‖)
    exact (hMargin.trans (hTrial u)).trans (hSchur (J u))
  have hExt (u : FiniteCoreRows E) :
      δ*‖finiteLiftAntiDiagonal E u‖^2 ≤
        (inner ℂ (finiteLiftAntiDiagonal E u) (D (finiteLiftAntiDiagonal E u))).re := by
    have hMargin := mul_le_mul_of_nonneg_right
      (min_le_right δc (panelExteriorDetuning i-15)) (sq_nonneg ‖finiteLiftAntiDiagonal E u‖)
    exact hMargin.trans (finiteLiftExteriorAntiDiagonal_positive S i e he.2 u)
  have hES : E ⊆ S := Finset.sdiff_subset
  have hFE : Disjoint F E :=
    Finset.disjoint_left.mpr (fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx)
  have hCover : F ∪ E = S := Finset.union_sdiff_of_subset hS
  exact exists_uniform_literalSection_of_core_exterior_gap F E S hS hES hFE hCover i e
    Q hQeq J hJ δ ((r.exteriorInverseBound : ℝ)*15) hδ hQnorm hDimJ hCore hExt

theorem noFlatOn_middle_of_lowerComparisonInertia
    (hCert : ∀ i : Fin 7,
      let h := finiteComparisonMatrix_isHermitian (windowRow i) false
      {j | h.eigenvalues j < 0}.ncard = (windowRow i).negativeCount ∧
        ∀ j, h.eigenvalues j ≠ 0) :
    NoFlatOn Class49.tensor.field
      (Set.Icc (Class56.physicalScale*(718/100)) (Class56.physicalScale*(1238/100))) := by
  apply noFlatOn_middle_of_uniform_positiveLiteralLift
  intro i e he
  obtain ⟨δc,hδc,J,hJ,hDimJ,hTrial⟩ :=
    exists_literalLower_positiveComparisonTrial i (hCert i).1 (hCert i).2
  have hδ : 0 < min δc (panelExteriorDetuning i-15) := lt_min hδc (panelExteriorTrialGap_pos i)
  let q := ((windowRow i).exteriorInverseBound : ℝ)*15
  refine ⟨transverseDisk (windowRow i), liftSchurUniformGap _ q, liftSchurUniformGap_pos hδ q, ?_⟩
  exact literalLowerComparison_trialSection i e he δc hδc J hJ hDimJ hTrial

/-- An ordinary-kernel acceptance proof for the seven lower endpoint
replays discharges the literal physical middle comparison. -/
theorem noFlatOn_middle_of_cachedLowerReplay208
    (hCheck : ∀ i : Fin 7, cachedReplay208_checks i false = true) :
    NoFlatOn Class49.tensor.field
      (Set.Icc (Class56.physicalScale*(718/100)) (Class56.physicalScale*(1238/100))) := by
  apply noFlatOn_middle_of_lowerComparisonInertia
  intro i
  exact literalComparison_inertia_of_replay208_checks i false
    (by simpa only [cachedReplay208_checks_eq] using hCheck i)

end PeriodicAcoustic.Class63
