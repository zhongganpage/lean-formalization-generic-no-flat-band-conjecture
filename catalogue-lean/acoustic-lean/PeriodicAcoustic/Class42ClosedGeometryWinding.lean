import PeriodicAcoustic.Class42RationalClosedChart

/-! The compact-window assumptions in the marked winding theorem follow
from smooth original data and a positive axial profile. -/

noncomputable section

open Filter Function MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff Topology

namespace PeriodicAcoustic.Class42

open Class35 Class37 Class39 Class40 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem closedSlopeField_smooth_entries
    (α : Cell → ℝ) (hα : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (G : TransverseCell → Matrix (Fin 2) (Fin 2) ℝ)
    (hG : ∀ i j, ContDiff ℝ ∞ (fun z : TransversePhase => G (transverseTorusProjection z) i j))
    (c : TransversePhase) (ψ : Cell → ℝ) (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection)) :
    ∀ i j, SmoothPeriodicScalar (fun x => (closedSlopeField α G c ψ x i j : ℂ)) := by
  let d (x : Cell) (j : Fin 2) := c j + realCoordinateDeriv j.succ ψ x
  have hψc : SmoothPeriodicScalar (fun x => (ψ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hψ
  have hD (j : Fin 2) : ContDiff ℝ ∞ (fun z : Phase => d (torusProjection z) j) := by
    have h := hψc.coordinateDerivative j.succ
    rw [coordinateDeriv_ofReal ψ hψc] at h
    apply contDiff_const.add
    simpa only [Function.comp_def,Complex.reCLM_apply,Complex.ofReal_re] using
      Complex.reCLM.contDiff.comp h
  have hG' (l m : Fin 2) :
      ContDiff ℝ ∞ (fun z : Phase => G (transversePoint (torusProjection z)) l m) :=
    (hG l m).comp (contDiff_pi.mpr fun k => contDiff_apply ℝ ℝ k.succ)
  have hLift (l : Fin 2) (i : Fin 3) :
      ContDiff ℝ ∞ (fun z : Phase => horizontalLift (d (torusProjection z)) l i) :=
    Fin.cases (hD l) (fun _ => contDiff_const) i
  intro i j
  have hAx : ContDiff ℝ ∞ (fun z : Phase => if i=0 ∧ j=0 then α (torusProjection z) else 0) := by
    split_ifs
    · simpa only [Function.comp_def,Complex.reCLM_apply,Complex.ofReal_re] using
        Complex.reCLM.contDiff.comp hα
    · exact contDiff_const
  have hTerm (l m : Fin 2) : ContDiff ℝ ∞ (fun z : Phase =>
      horizontalLift (d (torusProjection z)) l i * G (transversePoint (torusProjection z)) l m *
        horizontalLift (d (torusProjection z)) m j) :=
    ((hLift l i).mul (hG' l m)).mul (hLift m j)
  apply Complex.ofRealCLM.contDiff.comp
  change ContDiff ℝ ∞ (fun z : Phase => (if i=0 ∧ j=0 then α (torusProjection z) else 0) +
    ∑ l, ∑ m, horizontalLift (d (torusProjection z)) l i * G (transversePoint (torusProjection z)) l m *
      horizontalLift (d (torusProjection z)) m j)
  simp only [Fin.sum_univ_two]
  exact hAx.add (((hTerm 0 0).add (hTerm 0 1)).add ((hTerm 1 0).add (hTerm 1 1)))

private theorem closedSlopeField_axially_stationary_entries
    (α : Cell → ℝ) (G : TransverseCell → Matrix (Fin 2) (Fin 2) ℝ)
    (c : TransversePhase) {ψ : Cell → ℝ} (hp : TransverseFunction ψ)
    (t : ℝ) (x : Cell) (i j : Fin 3) (hij : ¬ (i=0 ∧ j=0)) :
    closedSlopeField α G c ψ (x+coordinateShift 0 t) i j = closedSlopeField α G c ψ x i j := by
  have hShift (y : Cell) : ψ (y+coordinateShift 0 t) = ψ y := by
    apply hp
    intro k hk
    simp [coordinateShift,Pi.single_eq_of_ne hk]
  have hD (k : Fin 2) :
      realCoordinateDeriv k.succ ψ (x+coordinateShift 0 t) = realCoordinateDeriv k.succ ψ x := by
    unfold realCoordinateDeriv
    apply congrArg (fun f : ℝ → ℝ => deriv f 0)
    funext s
    rw [show x+coordinateShift 0 t+coordinateShift k.succ s =
      x+coordinateShift k.succ s+coordinateShift 0 t by abel,hShift]
  have hT : transversePoint (x+coordinateShift 0 t) = transversePoint x := by
    funext k
    simp [transversePoint,coordinateShift]
  simp only [closedSlopeField,stationaryField,ite_eq_right hij,hD,hT]

private theorem closedSlopeField_elliptic_of_profile_floor
    {α : Cell → ℝ} (G : TransverseCell → Matrix (Fin 2) (Fin 2) ℝ)
    (c : TransversePhase) (ψ : Cell → ℝ) {a b : ℝ}
    (h : ∀ x, a ≤ α x)
    (hEll : RealElliptic (closedSlopeField (fun _ => a) G c ψ) b) :
    RealElliptic (closedSlopeField α G c ψ) b := by
  intro x ξ
  have heq (i j : Fin 3) :
      closedSlopeField α G c ψ x i j =
        closedSlopeField (fun _ => a) G c ψ x i j +
          (if i = 0 ∧ j = 0 then α x-a else 0) := by
    simp only [closedSlopeField,stationaryField]
    split_ifs <;> ring
  simp only [heq,add_mul,Finset.sum_add_distrib]
  apply (hEll x ξ).trans (le_add_of_nonneg_right _)
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  by_cases hij : i = 0 ∧ j = 0
  · obtain ⟨rfl,rfl⟩ := hij
    rw [ite_eq_left ⟨rfl,rfl⟩,← pow_two]
    exact mul_nonneg (sub_nonneg.mpr (h x)) (sq_nonneg _)
  · rw [ite_eq_right hij,zero_mul]

set_option maxHeartbeats 1800000 in
/-- For smooth positive symmetric transverse data and a fixed marked
closed slope, sufficiently rapid double winding preserves all-energy
omission of the original reference. -/
theorem eventually_noFlatOn_closed_chart_winding_of_smooth_geometry
    (η ζ : Fin 2 → TransverseCell → ℝ)
    (hη : ∀ j, ContDiff ℝ ∞ (η j ∘ transverseTorusProjection))
    (hζ : ∀ j, ContDiff ℝ ∞ (ζ j ∘ transverseTorusProjection))
    (hl : LeftInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (hr : RightInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (G : TransverseCell → Matrix (Fin 2) (Fin 2) ℝ)
    (hGs : ∀ i j, ContDiff ℝ ∞ (fun z : TransversePhase => G (transverseTorusProjection z) i j))
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : TransversePhase), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(z i*z j))
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    (hG : ∀ y i j, (∑ p, ∑ r, transverseDisplacementMatrix η y i p*G y p r*
      transverseDisplacementMatrix η y j r) = C i j)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hC : ∀ x : TransversePhase, c₀*(x 0^2+x 1^2) ≤ transverseQuadratic C x)
    (c : TransversePhase)
    {ψ : Cell → ℝ} (hp : TransverseFunction ψ) (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection))
    (α : Cell → ℝ) (hα : SmoothPeriodicScalar (fun x => (α x : ℂ))) (hαpos : ∀ x, 0 < α x)
    (β : TransverseFastCell → ℝ) (hβ : ContDiff ℝ ∞ (β ∘ transverseFastProjection))
    (hMean : ∀ x : Cell, (∫ u : TransverseCell, β (transverseFastPoint x u)) = 0)
    {a : ℝ} (ha : 0 < a)
    (hFloor : ∀ᶠ N : ℕ in atTop, ∀ x, a ≤ α x + β (transverseFastPoint x (N • transversePoint x)))
    (hBase : NoFlatOn (closedSlopeField α G c ψ) univ) :
    ∀ᶠ N : ℕ in atTop, NoFlatOn
      (closedSlopeField (fun x => α x + β (transverseFastPoint x (N • transversePoint x))) G c ψ) univ := by
  let A₀ := closedSlopeField α G c ψ
  have hαc : Continuous α := Complex.continuous_re.comp hα.continuous
  obtain ⟨x₀,_,hmin⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set Cell).Nonempty)
    hαc.continuousOn
  let a' := min a (α x₀)
  have ha' : 0 < a' := lt_min ha (hαpos x₀)
  have hαFloor (x : Cell) : a' ≤ α x := (min_le_right _ _).trans (hmin (mem_univ x))
  let A' := closedSlopeField (fun _ => a') G c ψ
  have hA' i j : Continuous (fun x => A' x i j) := Complex.continuous_re.comp
    (closedSlopeField_smooth_entries (fun _ => a') contDiff_const G hGs c ψ hψ i j).continuous
  have hA'pos : positiveField A' := by
    intro x v hv
    exact stationaryField_positive (fun _ => a') G (fun j => c j+realCoordinateDeriv j.succ ψ x)
      (fun _ => ha') hGpos x v hv
  obtain ⟨b,hb,hEll'⟩ := (positiveField_iff_uniform hA').mp hA'pos
  have hEll₀ : RealElliptic A₀ b := closedSlopeField_elliptic_of_profile_floor G c ψ hαFloor hEll'
  have hWound (N : ℕ) :
      woundAxialField A₀ β N =
        closedSlopeField (fun x => α x+β (transverseFastPoint x (N • transversePoint x))) G c ψ := by
    funext x i j
    simp only [A₀,woundAxialField,closedSlopeField,stationaryField]
    split_ifs <;> ring
  have hEll : ∀ᶠ N : ℕ in atTop, RealElliptic (woundAxialField A₀ β N) b := by
    filter_upwards [hFloor] with N hN
    rw [hWound]
    exact closedSlopeField_elliptic_of_profile_floor G c ψ
      (fun x => (min_le_left _ _).trans (hN x)) hEll'
  have hA i j : Continuous (fun x => A₀ x i j) := Complex.continuous_re.comp
    (closedSlopeField_smooth_entries α hα G hGs c ψ hψ i j).continuous
  have hs x i j : A₀ x i j = A₀ x j i :=
    stationaryField_symmetric α G (fun j => c j+realCoordinateDeriv j.succ ψ x) hGsym x i j
  have hWind := eventually_noFlatOn_closed_chart_winding_of_eventual_floor
    η ζ hη hζ hl hr G C hCsym hG hc₀ hC c hp hψ α hα β hβ hMean ha hFloor
    hA hs (closedSlopeField_smooth_entries α hα G hGs c ψ hψ 0 0)
    (closedSlopeField_axially_stationary_entries α G c hp) hb hEll₀ hEll hBase
  filter_upwards [hWind] with N hN
  rwa [hWound N] at hN

end PeriodicAcoustic.Class42
