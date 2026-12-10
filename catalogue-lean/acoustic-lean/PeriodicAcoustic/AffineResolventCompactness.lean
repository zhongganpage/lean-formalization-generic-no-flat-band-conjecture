import PeriodicAcoustic.CompactResolventSandwich
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-! Local uniform precompactness of resolvent curves with a common
inverse bound and a bounded affine direction in the form graph. -/

noncomputable section

open Set Metric
open scoped Topology NNReal BoundedContinuousFunction

namespace PeriodicAcoustic

variable {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Uniform Lipschitz families taking values in a fixed compact set have
compact closure in the sup norm. -/
theorem isCompact_uniformLipschitz_range {X Y : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MetricSpace Y] {Q : Set Y} (hQ : IsCompact Q) (L : ℝ≥0) :
    IsCompact {f : X →ᵇ Y | LipschitzWith L f ∧ ∀ x, f x ∈ Q} := by
  let A₁ : Set (X →ᵇ Y) := ⋂ (x : X) (y : X), {f | dist (f x) (f y) ≤ L * dist x y}
  let A₂ : Set (X →ᵇ Y) := ⋂ x : X, {f | f x ∈ Q}
  have hc₁ : IsClosed A₁ := isClosed_iInter fun x => isClosed_iInter fun y =>
    isClosed_le ((continuous_eval_const x).dist (continuous_eval_const y)) continuous_const
  have hc₂ : IsClosed A₂ := isClosed_iInter fun x => hQ.isClosed.preimage (continuous_eval_const x)
  have he : {f : X →ᵇ Y | LipschitzWith L f ∧ ∀ x, f x ∈ Q} = A₁ ∩ A₂ := by
    ext f
    simp only [mem_ofPred_eq,mem_inter_iff,A₁,A₂,mem_iInter,lipschitzWith_iff_dist_le_mul]
  rw [he]
  apply BoundedContinuousFunction.arzela_ascoli₂ Q hQ _ (hc₁.inter hc₂)
  · intro f x hf
    exact (mem_iInter.mp hf.2) x
  · apply UniformEquicontinuous.equicontinuous
    apply LipschitzWith.uniformEquicontinuous _ L
    intro f
    exact lipschitzWith_iff_dist_le_mul.mpr fun x y => (mem_iInter.mp ((mem_iInter.mp f.2.1) x)) y

omit [CompleteSpace G] in
/-- The resolvent identity, formulated without dividing by the step. -/
theorem ringInverse_difference_of_isUnit (S T : G →L[ℂ] G) (hS : IsUnit S) (hT : IsUnit T) :
    Ring.inverse S - Ring.inverse T = Ring.inverse S * (T-S) * Ring.inverse T := by
  rw [mul_sub,sub_mul,Ring.mul_inverse_cancel_right _ _ hT,Ring.inverse_mul_cancel S hS,one_mul]

/-- The uniform bound survives as a Lipschitz estimate for the sandwiched
inverse on the compact complex parameter domain. -/
theorem norm_sandwich_affine_inverse_difference (V : G →L[ℂ] H) (P D : G →L[ℂ] G)
    (z w : ℂ) {M B : ℝ} (hM : 0 ≤ M) (hB : ‖D‖ ≤ B)
    (hz : IsUnit (P+z • D)) (hw : IsUnit (P+w • D))
    (hIz : ‖Ring.inverse (P+z • D)‖ ≤ M) (hIw : ‖Ring.inverse (P+w • D)‖ ≤ M) :
    ‖V.comp ((Ring.inverse (P+z • D) - Ring.inverse (P+w • D)).comp V.adjoint)‖ ≤
      ‖V‖^2 * M^2 * B * ‖z-w‖ := by
  let T (s : ℂ) := P+s • D
  have hB₀ : 0 ≤ B := (norm_nonneg D).trans hB
  have hdiff : T w-T z = (w-z) • D := by dsimp [T]; rw [sub_smul]; abel
  have hin : ‖Ring.inverse (T z)-Ring.inverse (T w)‖ ≤ M^2*B*‖z-w‖ := by
    rw [ringInverse_difference_of_isUnit _ _ hz hw,hdiff]
    calc
      _ ≤ ‖Ring.inverse (T z) * ((w-z) • D)‖*‖Ring.inverse (T w)‖ := norm_mul_le _ _
      _ ≤ (‖Ring.inverse (T z)‖*‖(w-z) • D‖)*‖Ring.inverse (T w)‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (M*(‖w-z‖*B))*M := by rw [norm_smul]; gcongr
      _ = _ := by rw [norm_sub_rev]; ring
  calc
    _ ≤ ‖V‖ * ‖(Ring.inverse (T z)-Ring.inverse (T w)).comp V.adjoint‖ := V.opNorm_comp_le _
    _ ≤ ‖V‖ * (‖Ring.inverse (T z)-Ring.inverse (T w)‖ * ‖V‖) :=
      mul_le_mul_of_nonneg_left (by simpa only [ContinuousLinearMap.adjoint.norm_map]
        using (Ring.inverse (T z)-Ring.inverse (T w)).opNorm_comp_le V.adjoint) (norm_nonneg _)
    _ ≤ ‖V‖ * ((M^2*B*‖z-w‖)*‖V‖) := by gcongr
    _ = _ := by ring

/-- All such affine resolvent curves have compact closure in the
uniform operator norm on a fixed compact parameter set. -/
theorem isCompact_closure_affine_sandwich_curves (V : G →L[ℂ] H) (hV : IsCompactOperator V)
    {S : Set ℂ} (hS : IsCompact S) (M B : ℝ) (hM : 0 ≤ M) (hB : 0 ≤ B) :
    IsCompact (closure {f : S →ᵇ (H →L[ℂ] H) | ∃ P D : G →L[ℂ] G, ‖D‖ ≤ B ∧
      ∀ z : S, IsUnit (P+(z : ℂ) • D) ∧ ‖Ring.inverse (P+(z : ℂ) • D)‖ ≤ M ∧
        f z = V.comp ((Ring.inverse (P+(z : ℂ) • D)).comp V.adjoint)}) := by
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let C := closure {T : H →L[ℂ] H | ∃ U : G →L[ℂ] G, ‖U‖ ≤ M ∧ T = V.comp (U.comp V.adjoint)}
  let L : ℝ≥0 := ⟨‖V‖^2*M^2*B,by positivity⟩
  have hC : IsCompact C := isCompact_closure_compact_sandwich V hV M hM
  have hcompact := isCompact_uniformLipschitz_range (X := S) hC L
  apply hcompact.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hcompact.isClosed
  rintro f ⟨P,D,hD,hf⟩
  refine ⟨lipschitzWith_iff_dist_le_mul.mpr fun z w => ?_,fun z => ?_⟩
  · rw [(hf z).2.2,(hf w).2.2,dist_eq_norm]
    change _ ≤ ‖V‖^2*M^2*B*dist (z : ℂ) (w : ℂ)
    rw [dist_eq_norm]
    rw [← ContinuousLinearMap.comp_sub,← ContinuousLinearMap.sub_comp]
    exact norm_sandwich_affine_inverse_difference V P D z w hM hD (hf z).1 (hf w).1 (hf z).2.1 (hf w).2.1
  · apply subset_closure
    exact ⟨_,(hf z).2.1,(hf z).2.2⟩

end PeriodicAcoustic
