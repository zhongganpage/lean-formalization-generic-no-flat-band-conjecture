import PeriodicAcoustic.AxialGenericityUnconditional
import PeriodicAcoustic.ConstantIncrementGenericity
import Mathlib.Data.Finset.Lattice.Fold

/-! Finite adjustment panels and uniform spectral clearance for compact
families of coefficients. The topology controls the bounded multiplication
operators for each matrix entry. -/

noncomputable section

open Set Filter
open scoped Topology

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- For each energy in the window, one of the two comparison fibres omits
every energy at distance less than the given radius. -/
def TwoPhaseWindowClearance (A : Field) (k l : Phase) (I : Set ℝ) (r : ℝ) : Prop :=
  ∀ E ∈ I, (∀ e, |e-E| < r → ¬ Present A k e) ∨ (∀ e, |e-E| < r → ¬ Present A l e)

theorem TwoPhaseWindowClearance.mono_radius {A : Field} {k l : Phase} {I : Set ℝ} {r q : ℝ}
    (h : TwoPhaseWindowClearance A k l I r) (hq : q ≤ r) : TwoPhaseWindowClearance A k l I q :=
  fun E hE => (h E hE).imp (fun hk e he => hk e (he.trans_le hq)) (fun hl e he => hl e (he.trans_le hq))

/-- At a pairwise separated tensor, a compact energy window has a positive
clearance which persists on a neighborhood in the coefficient family. -/
theorem eventually_twoPhaseWindowClearance {X : Type*} [TopologicalSpace X]
    (A : X → Field) (hA : ∀ x, BoundedField (A x))
    (hc : ∀ i j, Continuous (fun x => fieldEntryCLM (A x) (hA x) i j))
    (x₀ : X) {a : ℝ} (ha : 0 < a) (hell : RealElliptic (A x₀) a)
    (k l : Phase) (I : Set ℝ) (hI : IsCompact I)
    (hsep : ∀ E ∈ I, ¬ (Present (A x₀) k E ∧ Present (A x₀) l E)) :
    ∃ r > 0, ∀ᶠ x in 𝓝 x₀, TwoPhaseWindowClearance (A x) k l I r := by
  let P (q : X × (ℝ × ℝ)) (E : ℝ) :=
    IsUnit (formPencil (A q.1) (hA q.1) (E+q.2.1) k) ∨
    IsUnit (formPencil (A q.1) (hA q.1) (E+q.2.2) l)
  have hnear : ∀ᶠ q : X × (ℝ × ℝ) in 𝓝 (x₀,(0,0)), ∀ E ∈ I, P q E := by
    apply hI.eventually_forall_of_forall_eventually
    intro E hE
    have hUnits : IsOpen {T : formGraph 0 →L[ℂ] formGraph 0 | IsUnit T} :=
      Units.isOpen (R := formGraph 0 →L[ℂ] formGraph 0)
    have hg : IsOpen {p : (X × (ℝ × ℝ)) × ℝ | P p.1 p.2} := by
      apply IsOpen.union
      · have hc₀ : Continuous (fun p : (X × (ℝ × ℝ)) × ℝ => (p.1.1,p.2+p.1.2.1)) := by fun_prop
        exact hUnits.preimage ((continuous_parametric_formPencil A hA hc k).comp hc₀)
      · have hc₁ : Continuous (fun p : (X × (ℝ × ℝ)) × ℝ => (p.1.1,p.2+p.1.2.2)) := by fun_prop
        exact hUnits.preimage ((continuous_parametric_formPencil A hA hc l).comp hc₁)
    apply hg.mem_nhds
    change P (x₀,(0,0)) E
    have h := not_and_or.mp (hsep E hE)
    simp only [P,add_zero]
    exact h.imp ((isUnit_formPencil_iff_omitted _ _ a ha hell E k).mpr)
      ((isUnit_formPencil_iff_omitted _ _ a ha hell E l).mpr)
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hnear
  obtain ⟨D₀,hD₀,D₁,hD₁,hD⟩ := mem_nhds_prod_iff.mp hV
  obtain ⟨r₀,hr₀,h₀⟩ := Metric.mem_nhds_iff.mp hD₀
  obtain ⟨r₁,hr₁,h₁⟩ := Metric.mem_nhds_iff.mp hD₁
  refine ⟨min r₀ r₁,lt_min hr₀ hr₁,?_⟩
  filter_upwards [hU] with x hx
  intro E hE
  by_contra h
  push Not at h
  obtain ⟨⟨e₀,he₀,hp₀⟩,⟨e₁,he₁,hp₁⟩⟩ := h
  have hd₀ : e₀-E ∈ D₀ := h₀ (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact he₀.trans_le (min_le_left _ _))
  have hd₁ : e₁-E ∈ D₁ := h₁ (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact he₁.trans_le (min_le_right _ _))
  have hu := hUV (show (x,(e₀-E,e₁-E)) ∈ U ×ˢ V from ⟨hx,hD ⟨hd₀,hd₁⟩⟩) E hE
  change P (x,(e₀-E,e₁-E)) E at hu
  simp only [P,show E + (e₀-E) = e₀ by ring,show E + (e₁-E) = e₁ by ring] at hu
  have hbad (j : Phase) (e : ℝ) (hp : Present (A x) j e) : ¬ IsUnit (formPencil (A x) (hA x) e j) := by
    intro hi
    obtain ⟨u,hu,hzero⟩ := (present_iff_formPencil_kernel (A x) (hA x) e j).mp hp
    exact hu ((ContinuousLinearMap.isUnit_iff_bijective.mp hi).1
      (hzero.trans ((formPencil (A x) (hA x) e j).map_zero.symm)))
  exact hu.elim (hbad k e₀ hp₀) (hbad l e₁ hp₁)

/-- A compact coefficient family with pointwise separated adjustments has
a single finite list that works for the entire family and a uniform
positive clearance for its selected member. -/
theorem exists_compact_twoPhase_adjustment_panel {X : Type*} [TopologicalSpace X]
    (A : X → Field) (hA : ∀ x, BoundedField (A x))
    (hc : ∀ i j, Continuous (fun x => fieldEntryCLM (A x) (hA x) i j))
    (B : Field) (hB : BoundedField B) (k l : Phase)
    (K : Set X) (hK : IsCompact K) (I : Set ℝ) (hI : IsCompact I) (J : Set ℝ)
    (hgood : ∀ x ∈ K, ∃ s ∈ J, (∃ a > 0, RealElliptic (affineField (A x) B s) a) ∧
      ∀ E ∈ I, ¬ (Present (affineField (A x) B s) k E ∧ Present (affineField (A x) B s) l E)) :
    ∃ F : Finset ℝ, (↑F : Set ℝ) ⊆ J ∧ ∃ r > 0, ∀ x ∈ K,
      ∃ s ∈ F, TwoPhaseWindowClearance (affineField (A x) B s) k l I r := by
  classical
  by_cases hne : K.Nonempty
  · have hlocal (x : K) : ∃ s ∈ J, ∃ r > 0, ∃ U : Set X, x.1 ∈ U ∧ IsOpen U ∧
        ∀ y ∈ U, TwoPhaseWindowClearance (affineField (A y) B s) k l I r := by
      obtain ⟨s,hs,⟨a,ha,hell⟩,hp⟩ := hgood x.1 x.2
      have hcs (i j : Fin 3) : Continuous (fun y =>
        fieldEntryCLM (affineField (A y) B s) (affineField_bounded _ B (hA y) hB s) i j) := by
        rw [show (fun y => fieldEntryCLM (affineField (A y) B s)
            (affineField_bounded _ B (hA y) hB s) i j) =
            (fun y => fieldEntryCLM (A y) (hA y) i j + (s : ℂ) • fieldEntryCLM B hB i j) from
          funext fun y => fieldEntryCLM_affine (A y) B (hA y) hB s i j]
        exact (hc i j).add continuous_const
      obtain ⟨r,hr,hopen⟩ := eventually_twoPhaseWindowClearance (fun y => affineField (A y) B s)
        (fun y => affineField_bounded _ B (hA y) hB s) hcs x.1 ha hell k l I hI hp
      obtain ⟨U,hval,hU,hx⟩ := eventually_nhds_iff.mp hopen
      exact ⟨s,hs,r,hr,U,hx,hU,hval⟩
    choose s hs r hr U hx hU hval using hlocal
    obtain ⟨C,hC⟩ := hK.elim_finite_subcover U hU
      (fun x hx' => mem_iUnion.mpr ⟨⟨x,hx'⟩,hx ⟨x,hx'⟩⟩)
    have hCne : C.Nonempty := by
      obtain ⟨x,hx'⟩ := hne
      obtain ⟨p,hp,_⟩ := mem_iUnion₂.mp (hC hx')
      exact ⟨p,hp⟩
    refine ⟨C.image s, ?_, C.inf' hCne r, ?_, ?_⟩
    · intro t ht
      obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp ht
      exact hs p
    · change (0 : ℝ) < C.inf' hCne r
      rw [Finset.lt_inf'_iff]
      exact fun p _ => hr p
    · intro x hx'
      obtain ⟨p,hp,hxp⟩ := mem_iUnion₂.mp (hC hx')
      exact ⟨s p,Finset.mem_image_of_mem _ hp,(hval p x hxp).mono_radius (Finset.inf'_le r hp)⟩
  · rw [not_nonempty_iff_eq_empty] at hne
    exact ⟨∅, by simp, 1, zero_lt_one, by simp [hne]⟩

/-- The finite-panel conclusion of Class 198 on an operator-norm compact
family of coefficient multipliers, for the pure divergence-form operator. -/
theorem exists_compact_axial_adjustment_panel {X : Type*} [TopologicalSpace X]
    (A : X → Field) (hA : ∀ x, BoundedField (A x))
    (hAs : ∀ x y i j, A x y i j = A x y j i)
    (hc : ∀ i j, Continuous (fun x => fieldEntryCLM (A x) (hA x) i j)) (j : Fin 3)
    (K : Set X) (hK : IsCompact K) (I : Set ℝ) (hI : IsCompact I)
    (J : Set ℝ) (hJ : IsOpen J) (hJne : J.Nonempty)
    (hell : ∀ x ∈ K, J ⊆ axialAdjustmentDomain (A x) j) :
    ∃ F : Finset ℝ, (↑F : Set ℝ) ⊆ J ∧ ∃ r > 0, ∀ x ∈ K, ∃ s ∈ F,
      TwoPhaseWindowClearance (affineField (A x) (axialStiffnessField j) s) 0 (axialComparisonPhase j) I r := by
  apply exists_compact_twoPhase_adjustment_panel A hA hc (axialStiffnessField j)
    (axialStiffnessField_bounded j) 0 (axialComparisonPhase j) K hK I hI J
  intro x hx
  obtain ⟨s,hs,hsep⟩ := dense_iff_inter_open.mp
    ((axialAdjustment_collisions_countable (A x) (hA x) (hAs x) j).dense_compl ℝ) J hJ hJne
  exact ⟨s,hs,hell x hx hs,fun E _ h => hsep ⟨hell x hx hs,E,h⟩⟩

end PeriodicAcoustic
