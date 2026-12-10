import PeriodicAcoustic.Class36WindowStability
import PeriodicAcoustic.Class39OpticalDerivativeBounds

/-! Class 40 compact-window stability and its combination with a uniform
high-energy exclusion. The compact window uses only the uniform norm. -/

noncomputable section

open Filter Set MeasureTheory UnitAddTorus
open scoped ContDiff Topology

namespace PeriodicAcoustic.Class40

open Class35 Class39 Class43
attribute [local instance] circleHaarMeasureSpace

/-- Closed-slope compact windows persist under arbitrary continuous axial
profile perturbations that are uniformly small in value. -/
theorem closedSlopeField_noFlatOn_compact_of_small_profile_error
    (α : Cell → ℝ) (hα : Continuous α) (hαpos : ∀ x, 0 < α x)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j)
    (hGpos : ∀ y (v : TransversePhase), v ≠ 0 →
      0 < ∑ i, ∑ j, G y i j*(v i*v j))
    (c : TransversePhase) {ψ : Cell → ℝ} (hp : TransverseFunction ψ)
    (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection)) (I : Set ℝ) (hI : IsCompact I)
    (hflat : NoFlatOn (closedSlopeField α G c ψ) I) :
    ∃ ε > 0, ∀ r : Cell → ℝ, Continuous r → (∀ x, |r x| ≤ ε) →
      NoFlatOn (closedSlopeField (α+r) G c ψ) I := by
  let q := transportedAxialProfile α ψ
  have hq : Continuous q := Class36.continuous_transportedAxialProfile hα hψ
  have hqpos (x : Cell) : 0 < q x := hαpos _
  have hc := stationaryField_continuous q G c hq hG
  obtain ⟨a,ha,hell⟩ := (positiveField_iff_uniform hc).mp
    (stationaryField_positive q G c hqpos hGpos)
  have hbase : NoFlatOn (stationaryField q G c) I :=
    (closedSlopeField_noFlatOn_iff α G c hp hψ I).mp hflat
  obtain ⟨ε,hε,hnear⟩ :=
    exists_uniform_error_noFlatOn_of_isCompact _ (continuous_boundedField hc) ha hell I hI hbase
  refine ⟨ε,hε,fun r hr hSmall => ?_⟩
  let v := transportedAxialProfile r ψ
  have hv : Continuous v := Class36.continuous_transportedAxialProfile hr hψ
  rw [closedSlopeField_noFlatOn_iff _ G c hp hψ I]
  change NoFlatOn (stationaryField (q+v) G c) I
  exact hnear _ (continuous_boundedField (stationaryField_continuous _ G c (hq.add hv) hG))
    (Class36.stationaryField_add_profile_error q v G c hε.le (fun x => hSmall _))

/-- A nonnegative real fibre needs only the compact window and the
remaining upper energy tail to obtain all-energy omission. -/
theorem noFlatOn_univ_of_window_and_tail
    (A : Field) (hA : BoundedField A) {a M : ℝ}
    (ha : 0 ≤ a) (hell : RealElliptic A a)
    (hWindow : NoFlatOn A (Icc 0 M)) (hTail : NoFlatOn A (Ioi M)) :
    NoFlatOn A univ := by
  intro E _
  by_cases hE : E < 0
  · exact ⟨0,fun h => (not_le_of_gt hE) (present_nonneg ha hA hell h)⟩
  · by_cases hM : E ≤ M
    · exact hWindow E ⟨le_of_not_gt hE,hM⟩
    · exact hTail E (lt_of_not_ge hM)

/-- The all-energy anchor persists once the high-energy comparison is
uniform on a ball in the four-derivative axial norm. -/
theorem closedSlopeField_allEnergy_of_uniform_highEnergy
    (α : Cell → ℝ) (hα : Continuous α) (hαpos : ∀ x, 0 < α x)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j)
    (hGpos : ∀ y (v : TransversePhase), v ≠ 0 →
      0 < ∑ i, ∑ j, G y i j*(v i*v j))
    (c : TransversePhase) {ψ : Cell → ℝ} (hp : TransverseFunction ψ)
    (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection))
    (hbase : NoFlatOn (closedSlopeField α G c ψ) univ)
    (hhigh : ∃ ε > 0, ∃ M : ℝ, ∀ r : Cell → ℝ,
      SmoothPeriodicScalar (fun x => (r x : ℂ)) → AxialDerivativesBounded 4 ε r →
      NoFlatOn (closedSlopeField (α+r) G c ψ) (Ioi M)) :
    ∃ ε > 0, ∀ r : Cell → ℝ, SmoothPeriodicScalar (fun x => (r x : ℂ)) →
      AxialDerivativesBounded 4 ε r → NoFlatOn (closedSlopeField (α+r) G c ψ) univ := by
  obtain ⟨ρ,hρ,M,hTail⟩ := hhigh
  obtain ⟨δ,hδ,hWindow⟩ := closedSlopeField_noFlatOn_compact_of_small_profile_error
    α hα hαpos G hG hGpos c hp hψ (Icc 0 M) isCompact_Icc (fun E _ => hbase E (mem_univ E))
  obtain ⟨x₀,_,hMin⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set Cell).Nonempty)
    hα.continuousOn
  let ε := min (α x₀/2) (min ρ δ)
  have hε : 0 < ε := lt_min (by positivity [hαpos x₀]) (lt_min hρ hδ)
  have hερ : ε ≤ ρ := (min_le_right _ _).trans (min_le_left _ _)
  have hεδ : ε ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε,hε,fun r hr hbound => ?_⟩
  have hrc : Continuous r := Complex.continuous_re.comp hr.continuous
  have hs (x : Cell) : |r x| ≤ ε := hbound 0 (by decide) x
  have hpos (x : Cell) : 0 < (α+r) x := by
    have h₁ : α x₀ ≤ α x := hMin (mem_univ x)
    have h₂ := (abs_le.mp (hs x)).1
    have h₃ : ε ≤ α x₀/2 := min_le_left _ _
    change 0 < α x+r x
    linarith only [hαpos x₀,h₁,h₂,h₃]
  let q := transportedAxialProfile (α+r) ψ
  have hq : Continuous q := Class36.continuous_transportedAxialProfile (hα.add hrc) hψ
  have hc := stationaryField_continuous q G c hq hG
  obtain ⟨a,ha,hell⟩ := (positiveField_iff_uniform hc).mp
    (stationaryField_positive q G c (fun x => hpos _) hGpos)
  rw [closedSlopeField_noFlatOn_iff _ G c hp hψ univ]
  apply noFlatOn_univ_of_window_and_tail _ (continuous_boundedField hc) ha.le hell (M := M)
  · exact (closedSlopeField_noFlatOn_iff _ G c hp hψ _).mp
      (hWindow r hrc (fun x => (hs x).trans hεδ))
  · exact (closedSlopeField_noFlatOn_iff _ G c hp hψ _).mp
      (hTail r hr (fun n hn x => (hbound n hn x).trans hερ))

/-- A locally bounded high-energy cutoff becomes a single cutoff on
any compact set of parameters. -/
theorem exists_uniform_highEnergy_cutoff_of_isCompact {X : Type*} [TopologicalSpace X]
    (A : X → Field) (K : Set X) (hK : IsCompact K)
    (hlocal : ∀ x ∈ K, ∃ M : ℝ, ∀ᶠ y in 𝓝 x, y ∈ K → NoFlatOn (A y) (Ioi M)) :
    ∃ M : ℝ, ∀ x ∈ K, NoFlatOn (A x) (Ioi M) := by
  classical
  choose E hE using fun x : K => hlocal x x.property
  choose U hU hOpen hx using fun x : K => mem_nhds_iff.mp (hE x)
  have hcover : K ⊆ ⋃ x : K, U x := fun x h => mem_iUnion.mpr ⟨⟨x,h⟩,hx ⟨x,h⟩⟩
  obtain ⟨S,hS⟩ := hK.elim_finite_subcover U hOpen hcover
  let M := ∑ x ∈ S, max (E x) 0
  refine ⟨M,fun x hx E₀ hE₀ => ?_⟩
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hS hx)
  have hLE : E y ≤ M := (le_max_left _ _).trans
    (Finset.single_le_sum (fun z _ => le_max_right (E z) 0) hy)
  exact hU y hxy hx E₀ (hLE.trans_lt hE₀)

end PeriodicAcoustic.Class40

