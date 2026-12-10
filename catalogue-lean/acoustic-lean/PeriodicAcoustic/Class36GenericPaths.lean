import PeriodicAcoustic.Class36WindowStability
import PeriodicAcoustic.UniformApproximationAffineExceptions
import PeriodicAcoustic.UniformApproximationNamedEnumeration

/-! Positive closed-slope paths through an all-energy anchor. Fixed
bounded windows have finitely many exceptional scales on compact
parameter intervals, and the full positive path has countably many. -/

noncomputable section

open Filter Set UnitAddTorus
open scoped BigOperators ContDiff Topology

namespace PeriodicAcoustic.Class36

open Class35 Class43

/-- The scales for which the perturbed real axial profile remains positive. -/
def positiveProfileScales (α r : Cell → ℝ) : Set ℝ := {s | ∀ x, 0 < α x + s*r x}

private theorem axialSliceField_continuous_of_profile {r : Cell → ℝ} (hr : Continuous r)
    (i j : Fin 3) : Continuous (fun x => axialSliceField r x i j) := by
  unfold axialSliceField
  split_ifs
  · exact hr
  · exact continuous_const

private theorem stationaryField_affine_profile (α r : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (c : Fin 2 → ℝ) (s : ℝ) :
    affineField (stationaryField α G c) (axialSliceField r) s =
      stationaryField (fun x => α x+s*r x) G c := by
  funext x i j
  by_cases h : i = 0 ∧ j = 0
  · simp only [affineField, stationaryField, axialSliceField, ite_eq_left h]
    ring
  · simp [affineField, stationaryField, axialSliceField, h]

private theorem positive_profile_of_stationaryField (α : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (c : Fin 2 → ℝ)
    (hpos : positiveField (stationaryField α G c)) : ∀ x, 0 < α x := by
  intro x
  let w : Fin 3 → ℝ := Fin.cases 1 fun i => -c i
  have hw : w ≠ 0 := by
    intro he
    have hz := congrFun he 0
    norm_num [w] at hz
  have hq := hpos x w hw
  have hsum : (∑ i, ∑ j, stationaryField α G c x i j * (w i * w j)) = α x := by
    have h₁ (v : ℝ) (f : Fin 2 → ℝ) : Fin.cases v f 1 = f 0 := rfl
    have h₂ (v : ℝ) (f : Fin 2 → ℝ) : Fin.cases v f 2 = f 1 := rfl
    simp [Fin.sum_univ_three, Fin.sum_univ_two, stationaryField, horizontalLift, h₁, h₂, w]
    ring
  rwa [hsum] at hq

set_option maxHeartbeats 1000000 in
/-- Simultaneous finite-window finiteness and all-energy countability on
the full positive affine path with fixed transverse block and closed slope. -/
theorem closedSlope_scaledProfile_exceptions
    (α r : Cell → ℝ) (hα : Continuous α) (hr : Continuous r) (hpos : ∀ x, 0 < α x)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j * (z i * z j))
    (c : Fin 2 → ℝ) {ψ : Cell → ℝ} (hp : TransverseFunction ψ)
    (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection))
    (hanchor : NoFlatOn (closedSlopeField α G c ψ) univ) :
    let A (s : ℝ) := closedSlopeField (fun x => α x+s*r x) G c ψ
    {s ∈ positiveProfileScales α r | ¬ NoFlatOn (A s) univ}.Countable ∧
      ∀ l u M : ℝ, l ≤ u → Icc l u ⊆ positiveProfileScales α r →
        {s ∈ Icc l u | ∃ E ∈ Icc (0 : ℝ) M, Flat (A s) E}.Finite := by
  let q := transportedAxialProfile α ψ
  let v := transportedAxialProfile r ψ
  let C := stationaryField q G c
  let B := axialSliceField v
  let A (s : ℝ) := closedSlopeField (fun x => α x+s*r x) G c ψ
  let D := incrementEllipticityDomain C B
  have hq : Continuous q := continuous_transportedAxialProfile hα hψ
  have hv : Continuous v := continuous_transportedAxialProfile hr hψ
  have hC := continuous_boundedField (stationaryField_continuous q G c hq hG)
  have hBc := axialSliceField_continuous_of_profile hv
  have hB := continuous_boundedField hBc
  have hDopen : IsOpen D := UniformAffineChecker.isOpen_natural_affine_domain C B hBc
  have hDeq : D = positiveProfileScales α r := by
    ext s
    change (∃ γ > 0, RealElliptic (affineField C B s) γ) ↔ ∀ x, 0 < α x+s*r x
    have hprof : Continuous (fun x => q x+s*v x) := hq.add (continuous_const.mul hv)
    rw [stationaryField_affine_profile q v G c s, ← positiveField_iff_uniform
      (stationaryField_continuous (fun x => q x+s*v x) G c hprof hG)]
    constructor
    · intro h x
      have hx := positive_profile_of_stationaryField _ G c h
        (displacementMap (shearDisplacement (-ψ)) x)
      simpa only [q, v, transportedAxialProfile, Function.comp_apply, shearMap_leftInverse hp x] using hx
    · intro h
      exact stationaryField_positive _ G c (fun x => h _) hGpos
  have h0 : (0 : ℝ) ∈ D := by
    rw [hDeq]
    simpa [positiveProfileScales] using hpos
  have hSym (s : ℝ) (x : Cell) (i j : Fin 3) : affineField C B s x i j = affineField C B s x j i := by
    rw [stationaryField_affine_profile q v G c s]
    exact stationaryField_symmetric _ G c hGsym x i j
  have hAnchor : NoFlatOn C univ := (closedSlopeField_noFlatOn_iff α G c hp hψ univ).mp hanchor
  have hf (s E : ℝ) : Flat (A s) E ↔ Flat (affineField C B s) E := by
    have htrans : transportedAxialProfile (fun x => α x+s*r x) ψ = (fun x => q x+s*v x) := rfl
    have he (k : Phase) : Present (A s) k E ↔ Present (affineField C B s) k E := by
      rw [stationaryField_affine_profile q v G c s, ← htrans]
      exact closedSlopeField_present_iff (fun x => α x+s*r x) G c hp hψ k E
    exact ⟨fun h k => (he k).mp (h k), fun h k => (he k).mpr (h k)⟩
  have hFinite (l u M : ℝ) (hlu : l ≤ u) (hI : Icc l u ⊆ D) :
      {s ∈ Icc l u | ∃ E ∈ Icc (0 : ℝ) M, Flat (A s) E}.Finite := by
    simpa only [← hf] using UniformAffineCover.affine_flatParameters_finite_on_window C B hC hB
      hDopen (UniformAffineCover.incrementDomain_ordConnected C B).isPreconnected h0 hSym
      (fun _ h => h) hAnchor hlu hI (E₀ := 0) (E₁ := M) le_rfl
  change {s ∈ positiveProfileScales α r | ¬ NoFlatOn (A s) univ}.Countable ∧ _
  refine ⟨?_, fun l u M hlu hI => hFinite l u M hlu (by rwa [hDeq])⟩
  classical
  let bad (p : ℚ × ℚ × ℕ) : Set ℝ :=
    if (p.1 : ℝ) ≤ p.2.1 ∧ Icc (p.1 : ℝ) p.2.1 ⊆ D then
      {s ∈ Icc (p.1 : ℝ) p.2.1 | ∃ E ∈ Icc (0 : ℝ) (p.2.2 : ℝ), Flat (A s) E}
    else ∅
  have hBad (p : ℚ × ℚ × ℕ) : (bad p).Countable := by
    unfold bad
    split_ifs with h
    · exact (hFinite _ _ _ h.1 h.2).countable
    · exact countable_empty
  apply (countable_iUnion hBad).mono
  rintro s ⟨hs, hb⟩
  have hsD : s ∈ D := by rwa [hDeq]
  simp only [noFlatOn_iff_not_flat,mem_univ,forall_true_left,not_forall,not_not] at hb
  obtain ⟨E,hE⟩ := hb
  have hsEll : ∃ γ > 0, RealElliptic (affineField C B s) γ := hsD
  obtain ⟨γ,hγ,hEll⟩ := hsEll
  have hE₀ := present_nonneg hγ.le (affineField_bounded C B hC hB s) hEll ((hf s E).mp hE 0)
  obtain ⟨m, hm⟩ := exists_nat_ge E
  obtain ⟨l,u,hsI,hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hDopen.mem_nhds hsD)
  obtain ⟨l',hll',hl's⟩ := exists_rat_btwn hsI.1
  obtain ⟨u',hsu',hu'u⟩ := exists_rat_btwn hsI.2
  have hlu : (l' : ℝ) ≤ u' := (hl's.trans hsu').le
  have hsub : Icc (l' : ℝ) u' ⊆ D := fun t ht => hI ⟨hll'.trans_le ht.1, ht.2.trans_lt hu'u⟩
  refine mem_iUnion.mpr ⟨(l',u',m),?_⟩
  simpa only [bad, ite_eq_left (And.intro hlu hsub)] using
    (show s ∈ {t ∈ Icc (l' : ℝ) u' | ∃ e ∈ Icc (0 : ℝ) (m : ℝ), Flat (A t) e} from
      ⟨⟨hl's.le,hsu'.le⟩,E,⟨hE₀,hm⟩,hE⟩)

/-- The verified first-harmonic closed-slope class is an all-energy
anchor for a path in any continuous axial perturbation direction. -/
theorem closedSlopeFirstHarmonic_scaledProfile_exceptions
    (a : TransverseCell → ℝ) (ha : Continuous a) (β : TransverseCell → ℂ) (hβ : Continuous β)
    (hcontrast : ∀ y, 2 * ‖β y‖ < a y) (r : Cell → ℝ) (hr : Continuous r)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j * (z i * z j))
    (c : Fin 2 → ℝ) {ψ : Cell → ℝ} (hp : TransverseFunction ψ)
    (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection)) (homit : ∀ E, ∃ b, ¬ TransversePresent G b E) :
    let α := firstHarmonicProfile a β
    let A (s : ℝ) := closedSlopeField (fun x => α x+s*r x) G c ψ
    {s ∈ positiveProfileScales α r | ¬ NoFlatOn (A s) univ}.Countable ∧
      ∀ l u M : ℝ, l ≤ u → Icc l u ⊆ positiveProfileScales α r →
        {s ∈ Icc l u | ∃ E ∈ Icc (0 : ℝ) M, Flat (A s) E}.Finite := by
  exact closedSlope_scaledProfile_exceptions _ r (firstHarmonicProfile_continuous ha hβ) hr
    (firstHarmonicProfile_pos a β hcontrast) G hG hGsym hGpos c hp hψ
    (closedSlopeAxialHarmonic_noFlatOn_of_transverse_omission 1 Nat.one_pos a ha β hβ hcontrast
      G hG hGsym hGpos c hp hψ univ (fun E _ => homit E))

end PeriodicAcoustic.Class36
