import PeriodicAcoustic.Class42IrrationalUniformHighEnergy
import PeriodicAcoustic.Class42WoundPhysicalWindow

/-! The Class 42 winding conclusion for a fixed constant transverse
matrix and a constant slope with an irrational component. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff Topology

namespace PeriodicAcoustic.Class42

open Class35 Class37 Class39 Class40 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem zero_fullTransversePotential :
    fullTransversePotential (fun _ => 0) continuous_const = (0 : CellL2 →L[ℂ] CellL2) := by
  ext u : 1
  apply MeasureTheory.Lp.ext
  filter_upwards [fullTransversePotential_ae (fun _ => 0) continuous_const u,
    MeasureTheory.Lp.coeFn_zero (α := Cell) (E := ℂ) (p := 2) (μ := volume)] with x h1 h2
  simpa only [zero_apply,h1,Complex.ofReal_zero,zero_mul,Pi.zero_apply] using h2.symm

private theorem stationaryField_elliptic_of_profile_floor
    {α : Cell → ℝ} (C : Matrix (Fin 2) (Fin 2) ℝ) (c : TransversePhase) {a b : ℝ}
    (h : ∀ x, a ≤ α x)
    (hEll : RealElliptic (stationaryField (fun _ => a) (fun _ => C) c) b) :
    RealElliptic (stationaryField α (fun _ => C) c) b := by
  intro x ξ
  have heq (i j : Fin 3) :
      stationaryField α (fun _ => C) c x i j =
        stationaryField (fun _ => a) (fun _ => C) c x i j +
          (if i = 0 ∧ j = 0 then α x-a else 0) := by
    simp only [stationaryField]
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
/-- Large smooth zero-fast-mean winding preserves all-energy omission of
a coupled reference in the constant transverse, irrational-slope geometry. -/
theorem eventually_noFlatOn_irrational_stationary_winding
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hC : ∀ x : TransversePhase, c₀*(x 0^2+x 1^2) ≤ transverseQuadratic C x)
    (c : TransversePhase) (hc : ∃ i : Fin 2, Irrational (c i))
    (α : Cell → ℝ) (hα : SmoothPeriodicScalar (fun x => (α x : ℂ))) (hαpos : ∀ x, 0 < α x)
    (β : TransverseFastCell → ℝ) (hβ : ContDiff ℝ ∞ (β ∘ transverseFastProjection))
    (hMean : ∀ x : Cell, (∫ u : TransverseCell, β (transverseFastPoint x u)) = 0)
    {a : ℝ} (ha : 0 < a)
    (hFloor : ∀ (N : ℕ) x, a ≤ α x + β (transverseFastPoint x (N • transversePoint x)))
    (hBase : NoFlatOn (stationaryField α (fun _ => C) c) univ) :
    ∀ᶠ N : ℕ in atTop, NoFlatOn
      (stationaryField (fun x => α x + β (transverseFastPoint x (N • transversePoint x)))
        (fun _ => C) c) univ := by
  let d (N : ℕ) (x : Cell) := β (transverseFastPoint x (N • transversePoint x))
  let P (N : ℕ) := α+d N
  let A₀ := stationaryField α (fun _ => C) c
  let A (N : ℕ) := stationaryField (P N) (fun _ => C) c
  have hαc : Continuous α := Complex.continuous_re.comp hα.continuous
  obtain ⟨x₀,_,hmin⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set Cell).Nonempty)
    hαc.continuousOn
  let af := min a (α x₀)
  have haf : 0 < af := lt_min ha (hαpos x₀)
  have hBaseFloor (x : Cell) : af ≤ α x := (min_le_right _ _).trans (hmin (mem_univ x))
  have hPFloor (N : ℕ) (x : Cell) : af ≤ P N x := (min_le_left _ _).trans (hFloor N x)
  have hds (N : ℕ) : SmoothPeriodicScalar (fun x => (d N x : ℂ)) := transverseFastWinding_smooth hβ N
  have hPs (N : ℕ) : SmoothPeriodicScalar (fun x => (P N x : ℂ)) := by
    change ContDiff ℝ ∞ (fun x : Phase => (P N (torusProjection x) : ℂ))
    simpa only [P,Pi.add_apply,Complex.ofReal_add,Function.comp_apply] using hα.add (hds N)
  obtain ⟨B₀,hB₀,hBBase⟩ := exists_axialDerivativesBounded_of_smooth hα 4
  obtain ⟨B₁,hB₁,_,hBWind⟩ := exists_transverseFastAxialDerivativesBounded hβ 4
  have hBudget (N : ℕ) : AxialDerivativesBounded 4 (B₀+B₁) (P N) :=
    hBBase.add (hBWind N) hα (hds N)
  obtain ⟨τ,hτ,hHigh⟩ := exists_uniform_highEnergy_omission_of_irrational_slope
    C hCsym hc₀ hC c hc haf (add_nonneg hB₀ hB₁) (fun _ => 0) continuous_const
  obtain ⟨T,hHighT⟩ := eventually_atTop.mp hHigh
  have hCpos := constantTransverse_pointwisePositive C hc₀ hC
  obtain ⟨q,hq,hqEll⟩ := (positiveField_iff_uniform
    (stationaryField_continuous (fun _ => af) (fun _ => C) c continuous_const (fun _ _ => continuous_const))).mp
      (stationaryField_positive (fun _ => af) (fun _ => C) c (fun _ => haf) hCpos)
  have hEll₀ : RealElliptic A₀ q := stationaryField_elliptic_of_profile_floor C c hBaseFloor hqEll
  have hEll (N : ℕ) : RealElliptic (A N) q := stationaryField_elliptic_of_profile_floor C c (hPFloor N) hqEll
  have hA₀ := stationaryField_continuous α (fun _ => C) c hαc (fun _ _ => continuous_const)
  have hA (N : ℕ) : BoundedField (A N) := continuous_boundedField
    (stationaryField_continuous (P N) (fun _ => C) c
      (Complex.continuous_re.comp (hPs N).continuous) (fun _ _ => continuous_const))
  have hAx : SmoothPeriodicScalar (fun x => (A₀ x 0 0 : ℂ)) := by
    let H : ℝ := ∑ l, ∑ m, horizontalLift c l 0 * C l m * horizontalLift c m 0
    have hs : SmoothPeriodicScalar (fun _ : Cell => (H : ℂ)) := contDiff_const
    change ContDiff ℝ ∞ (fun x : Phase => ((α (torusProjection x) + H : ℝ) : ℂ))
    simpa only [Complex.ofReal_add,Function.comp_apply] using hα.add hs
  have hStatic (t : ℝ) (x : Cell) (i j : Fin 3) (hij : ¬ (i = 0 ∧ j = 0)) :
      A₀ (x + coordinateShift 0 t) i j = A₀ x i j := by
    simp only [A₀,stationaryField,ite_eq_right hij]
  have hWound (N : ℕ) : woundAxialField A₀ β N = A N := by
    funext x i j
    simp only [woundAxialField,A₀,A,P,stationaryField,Pi.add_apply,d]
    split_ifs <;> ring
  obtain ⟨F,hCompact⟩ := exists_wound_original_coordinate_finite_omitting_panel
    A₀ hA₀ (stationaryField_symmetric α (fun _ => C) c (fun _ => hCsym))
    hAx hStatic β hβ hMean hq hEll₀ (fun N => by rw [hWound N]; exact hEll N)
    (Icc 0 (max 0 T)) isCompact_Icc (fun _ hx => hx.1) (fun E _ => hBase E (mem_univ E))
  filter_upwards [hCompact] with N hComp
  intro E _
  by_cases hn : E < 0
  · exact ⟨0,fun hp => hn.not_ge (present_nonneg hq.le (hA N) (hEll N) hp)⟩
  by_cases hEt : T ≤ E
  · obtain ⟨k,hk⟩ := (hHighT E hEt (P N) (hPs N) (hPFloor N) (hBudget N)).2
    rw [zero_fullTransversePotential,presentWithPotential_zero] at hk
    exact ⟨k,hk⟩
  · obtain ⟨k,_,hk⟩ := hComp E ⟨le_of_not_gt hn,(le_of_not_ge hEt).trans (le_max_right _ _)⟩
    rw [hWound N] at hk
    exact ⟨k,hk⟩

end PeriodicAcoustic.Class42
