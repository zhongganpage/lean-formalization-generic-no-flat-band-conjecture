import PeriodicAcoustic.Class43PeriodicShear
import PeriodicAcoustic.Class43TransverseRayleighMaximum

/-! The bottom windows in the original closed-slope coordinates. -/

noncomputable section

open Set UnitAddTorus Topology
open scoped ContDiff BigOperators

namespace PeriodicAcoustic.Class43

def planarProjection (y : TransversePhase) : TransverseCell :=
  fun j => (y j : UnitAddCircle)

def SmoothPlanarTensor (G : TransverseCell → Fin 2 → Fin 2 → ℝ) : Prop :=
  ∀ i j, ContDiff ℝ ∞ (fun y => G (planarProjection y) i j)

theorem SmoothPlanarTensor.continuous {G : TransverseCell → Fin 2 → Fin 2 → ℝ}
    (hG : SmoothPlanarTensor G) (i j : Fin 2) : Continuous (fun y => G y i j) := by
  have hq : IsQuotientMap planarProjection := by
    exact (IsOpenQuotientMap.piMap fun _ : Fin 2 =>
      (QuotientAddGroup.isOpenQuotientMap_mk :
        IsOpenQuotientMap (fun x : ℝ => (x : UnitAddCircle)))).isQuotientMap
  exact hq.continuous_iff.mpr (hG i j).continuous

/-- The single-phase omission consequence of Shargorodsky–Sobolev,
Theorem 2.6, for the smooth ordinary-mass planar acoustic operator. -/
def PlanarAcousticOmission : Prop :=
  ∀ (G : TransverseCell → Fin 2 → Fin 2 → ℝ), SmoothPlanarTensor G →
    (∀ y i j, G y i j = G y j i) →
    (∀ y (z : TransversePhase), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(z i*z j)) →
    ∀ E : ℝ, ∃ b : TransversePhase, ¬ TransversePresent G b E

private theorem transportedAxialProfile_continuous {α ψ : Cell → ℝ}
    (hα : Continuous α) (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection)) :
    Continuous (transportedAxialProfile α ψ) :=
  hα.comp (smooth_shearDisplacement hψ).map_continuous

/-- The strict shifted-sector test in the original coordinates. The planar
input gives a single omitted phase and the verified persistence theorem
produces omission in the open region picked by the strict test. -/
theorem closedSlopeField_not_flat_of_shiftedSectorBottom
    (planar : PlanarAcousticOmission) (α : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (b c : TransversePhase)
    (hα : Continuous α) (hG : SmoothPlanarTensor G)
    (hSym : ∀ y i j, G y i j = G y j i)
    (hPos : ∀ y (z : TransversePhase), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(z i*z j))
    {ψ : Cell → ℝ} (hp : TransverseFunction ψ) (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection))
    {a δ E : ℝ} (ha : 0 ≤ a) (hαa : ∀ x, a ≤ α x) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hE : E < shiftedSectorBottom (transportedAxialProfile α ψ) G
      (transportedAxialProfile_continuous hα hψ) (fun x => ha.trans (hαa (displacementMap (shearDisplacement ψ) x))) a δ b c) :
    ¬ Flat (closedSlopeField α G c ψ) E := by
  have hG₀ : RealElliptic (stationaryField (fun _ => 0) G 0) 0 := by
    apply stationaryHorizontal_zeroSlope_nonnegative
    intro y z
    by_cases hz : z = 0
    · simp [hz]
    · exact (hPos y z hz).le
  have h := stationaryField_not_flat_of_shiftedSectorBottom_relative
    (transportedAxialProfile α ψ) G b c (transportedAxialProfile_continuous hα hψ)
    hG.continuous hSym hG₀ ha (fun x => hαa (displacementMap (shearDisplacement ψ) x))
    hδ hδ₁
    (exists_transverse_omitted_in_open G hG.continuous hSym hPos E (planar G hG hSym hPos E)) hE
  exact fun hFlat => h fun k => (closedSlopeField_present_iff α G c hp hψ k E).mp (hFlat k)

/-- The basic 4π²a bottom window for arbitrary closed slope. -/
theorem closedSlopeField_noFlatOn_below_axialFloor
    (planar : PlanarAcousticOmission) (α : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (c : TransversePhase)
    (hα : Continuous α) (hG : SmoothPlanarTensor G)
    (hSym : ∀ y i j, G y i j = G y j i)
    (hPos : ∀ y (z : TransversePhase), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(z i*z j))
    {ψ : Cell → ℝ} (hp : TransverseFunction ψ) (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection))
    {a : ℝ} (ha : 0 ≤ a) (hαa : ∀ x, a ≤ α x) :
    NoFlatOn (closedSlopeField α G c ψ) (Iio (a*(2*Real.pi)^2)) := by
  refine (closedSlopeField_noFlatOn_iff α G c hp hψ _).mpr ?_
  refine stationaryField_noFlatOn_below_axialFloor (transportedAxialProfile α ψ) G c
    (transportedAxialProfile_continuous hα hψ) ha
    (fun x => hαa (displacementMap (shearDisplacement ψ) x)) hG.continuous hSym ?_ ?_
  · intro y z
    by_cases hz : z = 0
    · simp [hz]
    · exact (hPos y z hz).le
  · intro E _
    exact planar G hG hSym hPos E

/-- At zero mean slope the enlarged bottom window extends to the global
transverse Rayleigh maximum with the full axial slice potential. -/
theorem closedSlopeField_zeroSlope_noFlatOn_below_maximum
    (planar : PlanarAcousticOmission) (α : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hα : Continuous α) (hG : SmoothPlanarTensor G)
    (hSym : ∀ y i j, G y i j = G y j i)
    (hPos : ∀ y (z : TransversePhase), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(z i*z j))
    {ψ : Cell → ℝ} (hp : TransverseFunction ψ) (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection))
    {a : ℝ} (ha : 0 ≤ a) (hαa : ∀ x, a ≤ α x) :
    let q := transverseRayleighBottom (transportedAxialProfile α ψ) G
      (transportedAxialProfile_continuous hα hψ) (fun x => ha.trans (hαa (displacementMap (shearDisplacement ψ) x))) 0
    ∃ b, (∀ j, |b j| ≤ Real.pi) ∧ (∀ p, q p ≤ q b) ∧
      NoFlatOn (closedSlopeField α G 0 ψ) (Iio (q b)) := by
  obtain ⟨b, hb, hMax, hNF⟩ :=
    exists_stationaryField_zeroSlope_noFlatOn_below_maximum_of_omission
      (transportedAxialProfile α ψ) G (transportedAxialProfile_continuous hα hψ)
      hG.continuous hSym hPos ha
      (fun x => hαa (displacementMap (shearDisplacement ψ) x)) (planar G hG hSym hPos)
  exact ⟨b, hb, hMax, (closedSlopeField_noFlatOn_iff α G 0 hp hψ _).mpr hNF⟩

end PeriodicAcoustic.Class43
