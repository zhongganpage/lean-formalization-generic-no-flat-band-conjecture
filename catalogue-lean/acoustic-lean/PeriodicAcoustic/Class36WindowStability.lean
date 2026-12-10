import PeriodicAcoustic.Class35HarmonicNoFlat
import PeriodicAcoustic.CompactWindowStability
import PeriodicAcoustic.UniformApproximationCertificate

/-! Compact physical energy windows for perturbations of a closed-slope
first-harmonic profile. The radius can depend on the selected energy window. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff Topology

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- Every compact no-flat window of an elliptic tensor is stable under a
uniform essential-supremum perturbation of its entries. -/
theorem exists_uniform_error_noFlatOn_of_isCompact (A : Field) (hA : BoundedField A)
    {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a)
    (I : Set ℝ) (hI : IsCompact I) (hflat : NoFlatOn A I) :
    ∃ ε > 0, ∀ B (_hB : BoundedField B), EntrywiseUniformError B A ε → NoFlatOn B I := by
  let X := {B : Field // BoundedField B}
  let entry (B : X) : Fin 3 → Fin 3 → (CellL2 →L[ℂ] CellL2) := fieldEntryCLM B.val B.property
  let _ : TopologicalSpace X := TopologicalSpace.induced entry inferInstance
  let x₀ : X := ⟨A,hA⟩
  have hentry : Continuous entry := continuous_induced_dom
  have hc (i j : Fin 3) : Continuous (fun B : X => fieldEntryCLM B.val B.property i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hentry)
  have hnear := eventually_noFlatOn_of_compact Subtype.val Subtype.property hc x₀ a ha hell I hI hflat
  rw [nhds_induced, Filter.eventually_comap] at hnear
  obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨δ/2,by positivity,fun B hB herr => ?_⟩
  let x : X := ⟨B,hB⟩
  have hnorm : ‖entry x - entry x₀‖ ≤ δ/2 := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    exact fieldEntryCLM_sub_norm_le_of_uniform_error B A hB hA (by positivity) herr i j
  exact hball (y := entry x) (by rw [dist_eq_norm]; linarith only [hnorm,hδ]) x rfl

namespace Class36

open Class35 Class43

theorem continuous_transportedAxialProfile {r ψ : Cell → ℝ} (hr : Continuous r)
    (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection)) : Continuous (transportedAxialProfile r ψ) := by
  exact hr.comp (smooth_shearDisplacement hψ).map_continuous

theorem stationaryField_add_profile_error (α r : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (c : Fin 2 → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (hr : ∀ x, |r x| ≤ ε) :
    EntrywiseUniformError (stationaryField (fun x => α x + r x) G c)
      (stationaryField α G c) ε := by
  intro i j
  apply Eventually.of_forall
  intro x
  by_cases h : i = 0 ∧ j = 0
  · simpa only [stationaryField, ite_eq_left h, add_sub_add_right_eq_sub,
      add_sub_cancel_left] using hr x
  · simp [stationaryField, h, hε]

/-- For each compact window, the first-harmonic reference tolerates a
uniformly small axial perturbation while leaving the transverse block
and the closed slope fixed. A transverse omitting phase at each tested
energy suffices for this window statement. -/
theorem closedSlopeFirstHarmonic_noFlatOn_small_uniform_error
    (a : TransverseCell → ℝ) (ha : Continuous a) (β : TransverseCell → ℂ) (hβ : Continuous β)
    (hcontrast : ∀ y, 2 * ‖β y‖ < a y)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j * (z i * z j))
    (c : Fin 2 → ℝ) {ψ : Cell → ℝ} (hp : TransverseFunction ψ)
    (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection))
    (I : Set ℝ) (hI : IsCompact I) (homit : ∀ E ∈ I, ∃ b, ¬ TransversePresent G b E) :
    ∃ ε > 0, ∀ r : Cell → ℝ, Continuous r → (∀ x, |r x| ≤ ε) →
      NoFlatOn (closedSlopeField (fun x => firstHarmonicProfile a β x + r x) G c ψ) I := by
  let B := transportedFirstHarmonicCoefficient ψ β
  have hB : Continuous B := transportedFirstHarmonicCoefficient_continuous_of_smooth hψ hβ
  have hBc (y : TransverseCell) : 2 * ‖B y‖ < a y := by
    simpa only [B, transportedHarmonicCoefficient_norm] using hcontrast y
  let α := firstHarmonicProfile a B
  have hα : Continuous α := firstHarmonicProfile_continuous ha hB
  obtain ⟨γ,hγ,hfloor⟩ := (positiveField_iff_uniform (stationaryField_continuous α G c hα hG)).mp
    (stationaryField_positive α G c (firstHarmonicProfile_pos a B hBc) hGpos)
  have hflat := stationaryFirstHarmonic_noFlatOn_of_transverse_omission
    a ha B hB hBc G hG hGsym hGpos c I homit
  obtain ⟨ε,hε,hstable⟩ := exists_uniform_error_noFlatOn_of_isCompact (stationaryField α G c)
    (continuous_boundedField (stationaryField_continuous α G c hα hG)) hγ hfloor I hI hflat
  refine ⟨ε,hε,fun r hr hbound => ?_⟩
  rw [closedSlopeField_noFlatOn_iff _ G c hp hψ]
  let q := transportedAxialProfile r ψ
  have heq : transportedAxialProfile (fun x => firstHarmonicProfile a β x + r x) ψ =
      fun x => α x + q x := by
    have hbase : transportedAxialProfile (firstHarmonicProfile a β) ψ = α :=
      transportedAxialProfile_firstHarmonicProfile hp a β
    exact funext (fun x => congrArg (fun v : ℝ => v + q x) (congrFun hbase x))
  rw [heq]
  have hq : Continuous q := continuous_transportedAxialProfile hr hψ
  exact hstable _ (continuous_boundedField (stationaryField_continuous _ G c (hα.add hq) hG))
    (stationaryField_add_profile_error α q G c hε.le (fun x => hbound _))

end Class36

end PeriodicAcoustic
