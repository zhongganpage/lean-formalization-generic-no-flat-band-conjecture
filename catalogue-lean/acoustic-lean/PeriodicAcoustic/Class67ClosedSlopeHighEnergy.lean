import PeriodicAcoustic.Class67StationaryMatchedPhysical
import PeriodicAcoustic.Class67PointwiseHalfGap
import PeriodicAcoustic.Class37StrongTransverse

/-! The high-energy cutoff for the laboratory matched tensor with an
arbitrary smooth closed mixed form. -/

noncomputable section

open UnitAddTorus
open scoped ContDiff BigOperators

namespace PeriodicAcoustic.Class67

open Class37 Class43 Class66

/-- The literal matched tensor with slope given by its real periods
plus the differential of the periodic transverse potential. -/
def closedSlopeMatchedField (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (c : Fin 2 → ℝ) (ψ : Cell → ℝ) (γ : ℝ) : Field :=
  fun x i j => (if i = 0 ∧ j = 0 then α x else 0) +
    (1 + γ * α x) * closedSlopeField 0 G c ψ x i j

private theorem shearPullbackField_weighted_add (ψ : Cell → ℝ) (C D : Field) (q : Cell → ℝ)
    (x : Cell) (i j : Fin 3) :
    shearPullbackField ψ (fun x i j => C x i j + q x * D x i j) x i j =
      shearPullbackField ψ C x i j + q (displacementMap (shearDisplacement (-ψ)) x) *
        shearPullbackField ψ D x i j := by
  simp only [shearPullbackField_entry, mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro m _
  ring

theorem closedSlopeMatchedField_eq_shearPullback (α : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (c : Fin 2 → ℝ) {ψ : Cell → ℝ}
    (hp : TransverseFunction ψ) (γ : ℝ) :
    closedSlopeMatchedField α G c ψ γ =
      shearPullbackField ψ (stationaryMatchedField (transportedAxialProfile α ψ) G c γ) := by
  let b := transportedAxialProfile α ψ
  have hAxial (q : Cell → ℝ) :
      stationaryField q (fun _ _ _ => 0) c = fun x i j => if i = 0 ∧ j = 0 then q x else 0 := by
    funext x i j
    simp [stationaryField]
  have hAxialClosed :
      closedSlopeField α (fun _ _ _ => 0) c ψ =
        fun x i j => if i = 0 ∧ j = 0 then α x else 0 := by
    funext x i j
    simp [closedSlopeField, stationaryField]
  have hAx := shearPullbackField_stationary α (fun _ _ _ => 0) c hp
  rw [hAxialClosed] at hAx
  have hTr : transportedAxialProfile 0 ψ = 0 := rfl
  have hT := shearPullbackField_stationary 0 G c hp
  rw [hTr] at hT
  have hMatch : stationaryMatchedField b G c γ =
      fun x i j => stationaryField b (fun _ _ _ => 0) c x i j +
        (1 + γ * b x) * stationaryField 0 G c x i j := by
    rw [hAxial]
    rfl
  rw [hMatch]
  funext x i j
  rw [shearPullbackField_weighted_add, hAx, hT]
  have he : b (displacementMap (shearDisplacement (-ψ)) x) = α x :=
    congrArg α (shearMap_leftInverse hp x)
  rw [he]
  rfl

set_option maxHeartbeats 1200000 in
/-- A stationary positive transverse metric and a smooth closed mixed
form have the Class 67 high-energy cutoff at fixed positive matching
whenever the literal axial sign compressions have their common gap. -/
theorem exists_closedSlopeMatched_noFlatOn_highEnergy
    (α : Cell → ℝ) (hα : ∀ x, 0 < α x) (hαs : ContDiff ℝ ∞ (α ∘ torusProjection))
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hGc : ∀ i j, Continuous (fun y => G y i j))
    (hGs : ∀ i j, ContDiff ℝ ∞ (fun z : Phase => G (transversePoint (torusProjection z)) i j))
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j * (z i * z j))
    (c : Fin 2 → ℝ) {ψ : Cell → ℝ} (hψt : TransverseFunction ψ)
    (hψs : ContDiff ℝ ∞ (ψ ∘ torusProjection)) (γ τ₀ δ : ℝ)
    (hγ : 0 < γ) (hτ₀ : 0 < τ₀) (hδ : 0 < δ)
    (hHalf : PointwiseAxialHalfGap (fun x => matchedAxialCoefficient (α x) γ) (1/2) δ) :
    ∃ E₀ : ℝ, 0 ≤ E₀ ∧ NoFlatOn (closedSlopeMatchedField α G c ψ γ) (Set.Ici E₀) := by
  let b := transportedAxialProfile α ψ
  have hbpos (x : Cell) : 0 < b x := hα _
  have hbS := transportedAxialProfile_periodicSmooth α ψ (Complex.ofRealCLM.contDiff.comp hαs) hψs
  have hbRs : ContDiff ℝ ∞ (b ∘ torusProjection) := Complex.reCLM.contDiff.comp hbS
  have hPts : PointwiseAxialHalfGap (fun x => matchedAxialCoefficient (b x) γ) (1/2) δ := by
    change PointwiseAxialHalfGap
      (transportedAxialProfile (fun x => matchedAxialCoefficient (α x) γ) ψ) (1/2) δ
    exact PointwiseAxialHalfGap.transported _ _ _ hψt hHalf
  have hGap : ∀ hb, AxialHalfGap (fun x => matchedAxialCoefficient (b x) γ) hb (1/2) δ :=
    fun hb => AxialHalfGap.of_pointwise _ hb _ _ hPts
  obtain ⟨hA, e, he, hEll, E₀, hE₀, hInv⟩ := exists_stationaryMatched_isUnit_highEnergy
    b hbpos hbRs G hGc hGs hGsym hGpos c γ τ₀ δ hγ hτ₀ hδ hGap
  refine ⟨E₀, hE₀, ?_⟩
  intro E hE
  let z := complexLinkedPhase 0 c ((Real.pi : ℂ) + Complex.I * (matchedHeight τ₀ γ E : ℝ))
  have hOmit := not_flat_of_complex_injective (stationaryMatchedField b G c γ) hA e he hEll E z
    (ContinuousLinearMap.isUnit_iff_bijective.mp (hInv E hE 0)).1
  obtain ⟨k,hk⟩ := not_forall.mp hOmit
  refine ⟨k, ?_⟩
  rw [closedSlopeMatchedField_eq_shearPullback α G c hψt γ,
    shearPullbackField_present_iff hψt hψs]
  exact hk

end PeriodicAcoustic.Class67
