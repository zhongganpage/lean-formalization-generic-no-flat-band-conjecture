import PeriodicAcoustic.Class45CompensatedCharacterClearance
import PeriodicAcoustic.Class45CompensatedRowCompression

/-! Clearance of the literal finite axial correction in the mixed
physical shell for the two independent sampled fast scales. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped Classical BigOperators ContDiff

namespace PeriodicAcoustic.Class45

open Class35 Class37 Class38 Class39 Class41 Class43

attribute [local instance] circleHaarMeasureSpace

set_option maxHeartbeats 1900000 in
/-- The exact finite omitted matrix of the transformed two-fast
perturbation has arbitrarily small compression at a common real phase. -/
theorem exists_fixedAxialOptical_compensatedRowShell_clearance
    (a₀ : ℝ → ℝ) (ha₀ : ContDiff ℝ ∞ a₀) (hper : Function.Periodic a₀ 1)
    (hpos : ∀ t, 0 < a₀ t)
    (β : TransverseFastCell → ℝ) (hβ : ContDiff ℝ ∞ (β ∘ transverseFastProjection))
    (hMean : ∀ (x : Cell) (v : UnitAddCircle), (∫ u : UnitAddCircle, β (transverseFastPoint x ![u,v])) = 0)
    (B F : UnitAddCircle → ℝ) (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle)))
    (hFs : ContDiff ℝ ∞ (fun z : ℝ => F (z : UnitAddCircle)))
    {Bmin Bmax Flo Fhi : ℝ} (hBmin : 0 < Bmin) (hFlo : 0 < Flo)
    (hBbounds : ∀ z, Bmin ≤ B z ∧ B z ≤ Bmax) (hFbounds : ∀ z, Flo ≤ F z ∧ F z ≤ Fhi)
    (c : ℝ) (winding : ℕ → ℤ) (hwinding : ∀ N, |(winding N:ℝ)+c*N| ≤ 1/2)
    {ap₀ : ℝ} (hap₀ : 0 < ap₀)
    (hOne : RealElliptic (tiltedLayeredField (fun _ => 1) B F c) ap₀)
    (cut : ℕ) (rows : Finset ℤ) (s : ℂ) {L δ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ) :
    let G := tiltedTransverseMatrix B F c
    let hG := tiltedTransverseMatrix_continuous B F c (continuous_of_smooth_circle hBs) (continuous_of_smooth_circle hFs)
    let hGs := layeredTransverseMatrix_symmetric (fun z => B z+c^2*F z) (fun z => c*F z) F
    let Ch := fixedAxialOpticalDisplacement a₀ ha₀ hper hpos
    let J := axialProfile (opticalJacobian a₀ (fun _ => 1))
    let f := axialOpticalHalfDensity Ch.ψ J
    ∃ η > 0, ∃ N₀ : ℕ, ∀ (N M : ℕ) (E : ℝ), N₀ ≤ N → (M:ℝ) ≤ η*N → 0 ≤ E+L →
      let d := axialOpticalTransportedProfile Ch.ψ J
        (fun x => β (compensatedFastPoint N M (winding N) x))
      let U := axialDensityCorrection d f
      ∃ (hd : Continuous d) (hU : Continuous U) (b : TransversePhase) (p : ℝ)
        (hell : RealElliptic (stationaryField (fun _ => p) G 0) ap₀),
        let χ := finitePaddedShellProjection rows
          (fun r => (paddedTransverseRowShell G hG hGs p hap₀ hell b 0 E L r).starProjection)
        let K := finiteOmittedAxialMatrix cut rows
          (class39OmittedBlocks s (axialProfileMultiplier d hd) (axialProfileMultiplier U hU))
        ‖χ.comp (K.comp χ)‖ ≤ δ := by
  dsimp only
  let Ch := fixedAxialOpticalDisplacement a₀ ha₀ hper hpos
  let J := axialProfile (opticalJacobian a₀ (fun _ => 1))
  let f := axialOpticalHalfDensity Ch.ψ J
  let G := tiltedTransverseMatrix B F c
  let hG := tiltedTransverseMatrix_continuous B F c (continuous_of_smooth_circle hBs) (continuous_of_smooth_circle hFs)
  let hGs := layeredTransverseMatrix_symmetric (fun z => B z+c^2*F z) (fun z => c*F z) F
  have hG₀ (y : TransverseCell) (v : TransversePhase) : 0 ≤ ∑ i, ∑ j, G y i j*(v i*v j) := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (tiltedTransverseMatrix_positive B F c (fun z => hBmin.trans_le (hBbounds z).1)
        (fun z => hFlo.trans_le (hFbounds z).1) y v hv).le
  let P (r m : ℤ) := ‖class39ShiftedAxialMomentum s r * class39ShiftedAxialMomentum s m‖
  let X := ∑ r ∈ rows, ∑ m ∈ rows, (P r m+1)
  have hX : 0 ≤ X := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => add_nonneg (norm_nonneg _) zero_le_one
  let ε := δ/(X+1)
  have hε : 0 < ε := div_pos hδ (by positivity)
  obtain ⟨S,T,a,v,hS,hT,hApprox⟩ := exists_fixedAxialOptical_compensatedEntry_approximation
    a₀ ha₀ hper hpos β hβ hMean (half_pos hε) (half_pos hε)
  let R := S ∪ T
  have hR (n : TransverseFastIndex) (hn : n ∈ R) : n (Sum.inl 0) ≠ 0 :=
    (Finset.mem_union.mp hn).elim (hS n) (hT n)
  let sa := ∑ n ∈ S, ‖a n‖
  let sv := ∑ n ∈ T, ‖v n‖
  let Y := sa+sv+1
  have hsa : 0 ≤ sa := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hsv : 0 ≤ sv := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hY : 0 < Y := by dsimp only [Y]; linarith
  let τ := (ε/2)/Y
  have hτ : 0 < τ := div_pos (half_pos hε) hY
  have hτY : τ*Y = ε/2 := div_mul_cancel₀ _ hY.ne'
  have hsaτ : ε/2+τ*sa ≤ ε := by
    have h := mul_le_mul_of_nonneg_left (show sa ≤ Y from by dsimp only [Y]; linarith) hτ.le
    linarith only [h,hτY]
  have hsvτ : ε/2+τ*sv ≤ ε := by
    have h := mul_le_mul_of_nonneg_left (show sv ≤ Y from by dsimp only [Y]; linarith) hτ.le
    linarith only [h,hτY]
  obtain ⟨η,hη,N₀,hClear⟩ := exists_compensatedCharacter_paddedShell_clearance B F hBs hFs
    hBmin hFlo hBbounds hFbounds c winding hwinding hap₀ hOne hL hτ R hR
  refine ⟨η,hη,N₀,?_⟩
  intro N M E hN hM hEL
  let k := winding N
  let d := axialOpticalTransportedProfile Ch.ψ J (fun x => β (compensatedFastPoint N M k x))
  let U := axialDensityCorrection d f
  obtain ⟨hd,hU,hRow⟩ := hApprox N M k
  obtain ⟨b,p,hell,hp,hPad,hHops⟩ := hClear N M E hN hM hEL
  refine ⟨hd,hU,b,p,hell,?_⟩
  let Q (r : ℤ) := (paddedTransverseRowShell G hG hGs p hap₀ hell b 0 E L r).starProjection
  have hQadj (r : ℤ) (_ : r ∈ rows) : (Q r).adjoint = Q r :=
    ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr
      (fun u v => (paddedTransverseRowShell G hG hGs p hap₀ hell b 0 E L r).starProjection_isSymmetric u v)).symm
  have hQaxial (r : ℤ) (_ : r ∈ rows) (g : CellL2) : axialL2Projection 0 (Q r g) = Q r g :=
    paddedTransverseRowShell_axialZero_fixed G hG hGs hG₀ hp hap₀ hell b 0 hPad r
      (Submodule.starProjection_apply_mem _ g)
  have hQnorm (r : ℤ) (_ : r ∈ rows) : ‖Q r‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    simpa only [one_mul] using Submodule.norm_starProjection_apply_le _ u
  refine (finiteOmittedAxialMatrix_layeredShell_norm_le_of_compensatedWinding cut N M k rows s d U
    hd hU S T a v (hRow cut s) Q hQadj hQaxial hQnorm hτ.le
      (fun r _ m _ n hn => hHops n hn r m)).trans ?_
  calc
    _ ≤ ∑ r ∈ rows, ∑ m ∈ rows, (P r m+1)*ε := by
      apply Finset.sum_le_sum
      intro r _
      apply Finset.sum_le_sum
      intro m _
      change P r m*(ε/2+τ*sa)+(ε/2+τ*sv) ≤ _
      rw [add_mul,one_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hsaτ (norm_nonneg _)) hsvτ
    _ = X*ε := by simp only [X,Finset.sum_mul]
    _ ≤ δ := by
      have hx : 0 < X+1 := by positivity
      dsimp only [ε]
      rw [← mul_div_assoc]
      exact (div_le_iff₀ hx).mpr (by nlinarith only [hδ])

end PeriodicAcoustic.Class45
