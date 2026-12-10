import PeriodicAcoustic.Class214BranchNormalization
import PeriodicAcoustic.Class214CollisionConclusion
import PeriodicAcoustic.Class214RelativePanel
import PeriodicAcoustic.AxialLogCollisions

/-! Physical countability and compact-window finiteness for the two
constant-mode paths, with the standard Rellich theorem explicit. -/

noncomputable section

open Set Filter
open scoped Topology InnerProductSpace

namespace PeriodicAcoustic.Class214

/-- All scales except a countable set omit every energy at one of the two
comparison phases. The exceptional set in every compact scale and
bounded-above energy window is finite. -/
def ConstantModePathConclusion (A : ℝ → Field) (W : CellL2 →L[ℂ] CellL2) (t : Fin 3) : Prop :=
  {s ∈ Ici (0 : ℝ) | ∃ E, PresentWithPotential (A s) W 0 E ∧
    PresentWithPotential (A s) W (axialComparisonPhase t) E}.Countable ∧
  ∀ S M : ℝ, 0 ≤ S → {s ∈ Icc (0 : ℝ) S | ∃ E ≤ M, PresentWithPotential (A s) W 0 E ∧
    PresentWithPotential (A s) W (axialComparisonPhase t) E}.Finite

private theorem potential_shift (A : Field) (W : CellL2 →L[ℂ] CellL2)
    (k : Phase) (E c : ℝ) :
    PresentWithPotential A (W + (c : ℂ) • (1 : CellL2 →L[ℂ] CellL2)) k (E+c) ↔
      PresentWithPotential A W k E := by
  constructor <;> rintro ⟨u,hu,h⟩ <;> refine ⟨u,hu,fun v => ?_⟩
  · have hv := h v
    simp only [add_apply,smul_apply,one_apply_eq_self,inner_add_right,inner_smul_right,Complex.ofReal_add] at hv
    linear_combination hv
  · have hv := h v
    simp only [add_apply,smul_apply,one_apply_eq_self,inner_add_right,inner_smul_right,Complex.ofReal_add]
    linear_combination hv

private def shiftedPotential (W : CellL2 →L[ℂ] CellL2) : CellL2 →L[ℂ] CellL2 :=
  W + ((‖W‖+1 : ℝ) : ℂ) • 1

private theorem shiftedPotential_selfAdjoint (W : CellL2 →L[ℂ] CellL2) (hW : IsSelfAdjoint W) :
    IsSelfAdjoint (shiftedPotential W) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  have h : inner ℂ (W u) v = inner ℂ u (W v) := hW.isSymmetric u v
  change inner ℂ (shiftedPotential W u) v = inner ℂ u (shiftedPotential W v)
  simp only [shiftedPotential,add_apply,smul_apply,one_apply_eq_self,inner_add_left,inner_add_right,
    inner_smul_left,inner_smul_right,Complex.conj_ofReal,h]

private theorem conclusion_unshift (A : ℝ → Field) (W : CellL2 →L[ℂ] CellL2)
    (t : Fin 3) (h : ConstantModePathConclusion A (shiftedPotential W) t) :
    ConstantModePathConclusion A W t := by
  unfold ConstantModePathConclusion at *
  refine ⟨h.1.mono ?_,fun S M hS => (h.2 S (M+(‖W‖+1)) hS).subset ?_⟩
  · rintro s ⟨hs,E,h₀,h₁⟩
    exact ⟨hs,E+(‖W‖+1),
      (potential_shift _ _ _ _ _).mpr h₀,(potential_shift _ _ _ _ _).mpr h₁⟩
  · rintro s ⟨hs,E,hEM,h₀,h₁⟩
    exact ⟨hs,E+(‖W‖+1),add_le_add hEM le_rfl,
      (potential_shift _ _ _ _ _).mpr h₀,(potential_shift _ _ _ _ _).mpr h₁⟩

private theorem rellichBranchLists_conclusion (A B D : Field)
    (hA : BoundedField A) (hB : BoundedField B) (hD : BoundedField D)
    (β : ℝ → ℝ) (W : CellL2 →L[ℂ] CellL2) (t : Fin 3) {I : Set ℝ}
    (hI : IsPreconnected I) (hRay : Ici (0 : ℝ) ⊆ I) (hBeta : AnalyticOnNhd ℝ β I)
    (L : PathRellichBranches A B D β W 0 I)
    (R : PathRellichBranches A B D β W (axialComparisonPhase t) I)
    (hW : ComplexCoercive W 1)
    (hEll : ∀ S ≥ 0, ∃ a > 0, ∀ s ∈ Icc (0 : ℝ) S,
      RealElliptic (affineField (affineField A B s) D (β s)) a)
    (hL : ∀ i, ∃ e ∈ axialSquareValues 0,
      Tendsto (fun r => r*L.energy i r⁻¹) (𝓝[>] 0) (𝓝 e))
    (hR : ∀ i, ∃ e ∈ axialSquareValues Real.pi,
      Tendsto (fun r => r*R.energy i r⁻¹) (𝓝[>] 0) (𝓝 e)) :
    ConstantModePathConclusion (fun s => affineField (affineField A B s) D (β s)) W t := by
  let F (s : ℝ) := affineField (affineField A B s) D (β s)
  have hLarge : Ioi (1 : ℝ) ⊆ I := by
    intro s hs
    have hs' : 1 < s := hs
    exact hRay (show s ∈ Ici (0 : ℝ) from zero_le_one.trans hs'.le)
  choose Le Le_mem hLe using hL
  choose Re Re_mem hRe using hR
  have hLe' (i : ℕ) : Tendsto (fun r => r*(L.energy i r⁻¹+0)) (𝓝[>] 0) (𝓝 (Le i)) := by
    simpa only [add_zero] using hLe i
  have hRe' (i : ℕ) : Tendsto (fun r => r*(R.energy i r⁻¹+0)) (𝓝[>] 0) (𝓝 (Re i)) := by
    simpa only [add_zero] using hRe i
  have hCount := scale_path_collisions_countable F W 0 (axialComparisonPhase t) hI hLarge
    0 L.energy R.energy L.analytic R.analytic L.enumerates R.enumerates Le Re Le_mem Re_mem hLe' hRe'
  unfold ConstantModePathConclusion
  refine ⟨?_,?_⟩
  · apply hCount.mono
    rintro s ⟨hs,he⟩
    exact ⟨hRay hs,he⟩
  · intro S M hS
    have hSI : Icc (0 : ℝ) S ⊆ I := fun _ hs => hRay hs.1
    obtain ⟨a,ha,hfloor⟩ := hEll S hS
    have hCont : ContinuousOn (fun s => |deriv β s|) (Icc 0 S) := by
      apply ContinuousOn.abs
      intro s hs
      exact ((hBeta s (hSI hs)).deriv.continuousAt).continuousWithinAt
    obtain ⟨N,hN⟩ := (isCompact_Icc.image_of_continuousOn hCont).bddAbove
    have hBound (s : ℝ) (hs : s ∈ Icc 0 S) : |deriv β s| ≤ max 0 N :=
      (hN ⟨s,hs,rfl⟩).trans (le_max_right _ _)
    obtain ⟨Fl,hFl⟩ := pathRellich_finite_panel A B D hA hB hD β W 0 L hS ha zero_lt_one
      (le_max_left _ _) hSI hfloor hW hBound M
    obtain ⟨Fr,hFr⟩ := pathRellich_finite_panel A B D hA hB hD β W (axialComparisonPhase t) R hS ha
      zero_lt_one (le_max_left _ _) hSI hfloor hW hBound M
    exact scale_path_collisions_finite F W 0 (axialComparisonPhase t) hI hLarge hSI isCompact_Icc
      0 M L.energy R.energy L.analytic R.analytic Le Re Le_mem Re_mem hLe' hRe' Fl Fr hFl hFr

/-- The complete two-phase spectral conclusion for the inverse-trace
path. The only external spectral premise is the typed Rellich theorem. -/
theorem inverseTrace_path_all_scales (hRellich : PathRellichTheorem)
    (A : Field) (hA : BoundedField A) (hSym : ∀ x i j, A x i j = A x j i)
    (W : CellL2 →L[ℂ] CellL2) (hW : IsSelfAdjoint W)
    {a b ell : ℝ} (ha : 0 < a) (hb : 0 < b) (hell : 0 < ell) (t y : Fin 3)
    (hFloor : RealElliptic (inverseTraceFloorField A a b y) ell) :
    ConstantModePathConclusion (inverseTraceField A a b t y) W t := by
  let d := min (ell/2) (a^2/(2*(a+b)))
  let I := Ioi (-d)
  let B := axialStiffnessField t
  let D := axialStiffnessField y
  let Z := shiftedPotential W
  let β := fun s => -inverseTraceSubtraction a b s
  have hd : 0 < d := lt_min (half_pos hell) (by positivity)
  have hRay : Ici (0 : ℝ) ⊆ I := by
    intro s hs
    change -d < s
    exact (neg_lt_zero.mpr hd).trans_le hs
  have hLarge : Ioi (1 : ℝ) ⊆ I := by
    intro s hs
    have hs' : 1 < s := hs
    exact hRay (show s ∈ Ici (0 : ℝ) from zero_le_one.trans hs'.le)
  have hDen (s : ℝ) (hs : s ∈ I) : 0 < a^2+(a+b)*s := by
    have h₀ : d ≤ a^2/(2*(a+b)) := min_le_right _ _
    have h₁ := mul_le_mul_of_nonneg_left h₀ (add_pos ha hb).le
    rw [show (a+b)*(a^2/(2*(a+b))) = a^2/2 by
      have h := (add_pos ha hb).ne'
      field_simp] at h₁
    have hs' : -d < s := hs
    have h₂ := mul_lt_mul_of_pos_left hs' (add_pos ha hb)
    nlinarith only [h₁,h₂,sq_pos_of_pos ha]
  have hEll (s : ℝ) (hs : s ∈ I) : RealElliptic (inverseTraceField A a b t y s) (ell/2) := by
    have hs' : -d < s := hs
    have h₀ : d ≤ ell/2 := min_le_left _ _
    exact inverseTraceField_elliptic_of_reserve A ha hb hell t y hFloor
      (by linarith only [hs',h₀]) (hDen s hs)
  have hβ : AnalyticOnNhd ℝ β I := fun s hs =>
    (inverseTraceSubtraction_analyticAt (hDen s hs).ne').neg
  have hZ := shiftedPotential_selfAdjoint W hW
  have hZW : ComplexCoercive Z 1 := axial_shifted_zeroOrder_coercive W
  have hRel (k : Phase) : Nonempty (PathRellichBranches A B D β Z k I) :=
    hRellich A B D hA (axialStiffnessField_bounded t) (axialStiffnessField_bounded y)
      β Z hZ k I isOpen_Ioi (convex_Ioi _).isPreconnected hβ hSym
      (axialStiffnessField_symmetric t) (axialStiffnessField_symmetric y)
      (fun s hs => ⟨ell/2,half_pos hell,hEll s hs⟩)
  obtain ⟨L⟩ := hRel 0
  obtain ⟨R⟩ := hRel (axialComparisonPhase t)
  have hLim (k : Phase) (F : PathRellichBranches A B D β Z k I) (i : ℕ) :
      ∃ e ∈ axialSquareValues (k t), Tendsto (fun r => r*F.energy i r⁻¹) (𝓝[>] 0) (𝓝 e) := by
    refine inverseTrace_original_branch_limit A hA Z ha hb hell zero_lt_one t y k hFloor hZW
      hLarge (F.energy i) (F.state i) (F.normalized i) (F.equation i) ?_
    intro s hs
    have hD : deriv β s = -(deriv (inverseTraceSubtraction a b) s) := by
      exact ((inverseTraceSubtraction_analyticAt (hDen s hs).ne').differentiableAt.hasDerivAt.neg).deriv
    have h := F.speed i s hs
    simp only [B,D,weakForm_axialStiffnessField,hD,neg_mul,← sub_eq_add_neg] at h
    exact h
  apply conclusion_unshift _ W t
  exact rellichBranchLists_conclusion A B D hA (axialStiffnessField_bounded t)
    (axialStiffnessField_bounded y) β Z t (convex_Ioi _).isPreconnected hRay hβ L R hZW
    (fun _ _ => ⟨ell/2,half_pos hell,fun _ hs => hEll _ (hRay hs.1)⟩)
    (hLim 0 L) (fun i => by simpa [axialComparisonPhase] using hLim _ R i)

/-- The complete two-phase spectral conclusion for the determinant path.
The original active mean fixes the positive scale parameter, as checked
by the separate exact matrix identity. -/
theorem determinant_path_all_scales (hRellich : PathRellichTheorem)
    (A : Field) (hA : BoundedField A) (hSym : ∀ x i j, A x i j = A x j i)
    (P : Fin 3 → Fin 3 → ℝ) (hP : ∀ i j, P i j = P j i)
    (W : CellL2 →L[ℂ] CellL2) (hW : IsSelfAdjoint W)
    (J : Finset (Fin 3)) (q : ℕ) (t : Fin 3) (ht : t ∈ J)
    {γ a b : ℝ} (hγ : 0 < γ) (ha : 0 < a) (hb : 0 < b)
    (hSupported : ∀ x i j, i ∉ J ∨ j ∉ J → A x i j = 0)
    (hEllA : ∀ x (v : Fin 3 → ℝ), a*(∑ i ∈ J, v i^2) ≤ ∑ i, ∑ j, A x i j * (v i*v j))
    (hEllP : ∀ (v : Fin 3 → ℝ), b*(∑ i ∈ Finset.univ \ J, v i^2) ≤ ∑ i, ∑ j, P i j * (v i*v j)) :
    ConstantModePathConclusion (determinantField A P hP q γ t) W t := by
  let d := min (a/2) (2*γ)⁻¹
  let I := Ioi (-d)
  let B := axialStiffnessField t
  let D := (constantTensor P hP).field
  let Z := shiftedPotential W
  let β := passiveScale q γ
  have hd : 0 < d := lt_min (half_pos ha) (by positivity)
  have hRay : Ici (0 : ℝ) ⊆ I := by
    intro s hs
    change -d < s
    exact (neg_lt_zero.mpr hd).trans_le hs
  have hLarge : Ioi (1 : ℝ) ⊆ I := by
    intro s hs
    have hs' : 1 < s := hs
    exact hRay (show s ∈ Ici (0 : ℝ) from zero_le_one.trans hs'.le)
  have hPos (s : ℝ) (hs : s ∈ I) : 0 < 1+γ*s := by
    have h₀ : d ≤ (2*γ)⁻¹ := min_le_right _ _
    have h₁ := mul_le_mul_of_nonneg_left h₀ hγ.le
    rw [show γ*(2*γ)⁻¹ = 1/2 by field_simp] at h₁
    have hs' : -d < s := hs
    have h₂ := mul_lt_mul_of_pos_left hs' hγ
    nlinarith only [h₁,h₂]
  have hEll (s : ℝ) (hs : s ∈ I) :
      RealElliptic (determinantField A P hP q γ t s) (min (a/2) (β s*b)) := by
    have hs' : -d < s := hs
    have h₀ : d ≤ a/2 := min_le_left _ _
    exact determinantField_elliptic_of_block_floors A P hP J q γ t ht ha
      (by linarith only [hs',h₀]) (hPos s hs) hEllA hEllP
  have hβ : AnalyticOnNhd ℝ β I := fun s hs => passiveScale_analyticAt q (hPos s hs)
  have hZ := shiftedPotential_selfAdjoint W hW
  have hZW : ComplexCoercive Z 1 := axial_shifted_zeroOrder_coercive W
  have hDSym (x : Cell) (i j : Fin 3) : D x i j = D x j i := by simpa [D] using hP i j
  have hPD : RealElliptic D 0 := by
    intro x v
    simp only [D,constantTensor_field,zero_mul]
    exact (mul_nonneg hb.le (Finset.sum_nonneg fun i _ => sq_nonneg (v i))).trans (hEllP v)
  have hRel (k : Phase) : Nonempty (PathRellichBranches A B D β Z k I) :=
    hRellich A B D hA (axialStiffnessField_bounded t) (constantTensor P hP).boundedField
      β Z hZ k I isOpen_Ioi (convex_Ioi _).isPreconnected hβ hSym
      (axialStiffnessField_symmetric t) hDSym
      (fun s hs => ⟨min (a/2) (β s*b),
        lt_min (half_pos ha) (mul_pos (passiveScale_positive q (hPos s hs)) hb),hEll s hs⟩)
  obtain ⟨L⟩ := hRel 0
  obtain ⟨R⟩ := hRel (axialComparisonPhase t)
  have hLim (k : Phase) (F : PathRellichBranches A B D β Z k I) (i : ℕ) :
      ∃ e ∈ axialSquareValues (k t), Tendsto (fun r => r*F.energy i r⁻¹) (𝓝[>] 0) (𝓝 e) := by
    refine determinant_original_branch_limit A hA P hP Z J q t k hγ ha zero_lt_one
      hSupported hEllA hPD hZW hLarge (F.energy i) (F.state i) (F.normalized i) (F.equation i) ?_
    intro s hs
    have h := F.speed i s hs
    simp only [B,D,β,weakForm_axialStiffnessField] at h
    exact h
  have hEllCompact (S : ℝ) (hS : 0 ≤ S) : ∃ c > 0, ∀ s ∈ Icc (0 : ℝ) S,
      RealElliptic (determinantField A P hP q γ t s) c := by
    have hS' : S ∈ I := hRay hS
    refine ⟨min (a/2) (β S*b),
      lt_min (half_pos ha) (mul_pos (passiveScale_positive q (hPos S hS')) hb),?_⟩
    intro s hs
    have hs' : s ∈ I := hRay hs.1
    have hβS : β S ≤ β s := Real.rpow_le_rpow_of_nonpos (hPos s hs')
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hγ.le)) (neg_nonpos.mpr (by positivity))
    intro x v
    exact (mul_le_mul_of_nonneg_right
      (min_le_min_left _ (mul_le_mul_of_nonneg_right hβS hb.le))
      (Finset.sum_nonneg fun i _ => sq_nonneg (v i))).trans (hEll s hs' x v)
  apply conclusion_unshift _ W t
  exact rellichBranchLists_conclusion A B D hA (axialStiffnessField_bounded t)
    (constantTensor P hP).boundedField β Z t (convex_Ioi _).isPreconnected hRay hβ L R hZW
    hEllCompact (hLim 0 L) (fun i => by simpa [axialComparisonPhase] using hLim _ R i)

/-- The exceptional set for a physical flat energy is a subset of the
exceptional common-energy comparison set. -/
theorem flat_scales_countable_of_conclusion (A : ℝ → Field) (W : CellL2 →L[ℂ] CellL2)
    (t : Fin 3) (h : ConstantModePathConclusion A W t) :
    {s ∈ Ici (0 : ℝ) | ∃ E, ∀ k, PresentWithPotential (A s) W k E}.Countable := by
  apply h.1.mono
  rintro s ⟨hs,E,hE⟩
  exact ⟨hs,E,hE 0,hE (axialComparisonPhase t)⟩

end PeriodicAcoustic.Class214
