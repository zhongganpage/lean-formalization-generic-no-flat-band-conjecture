import PeriodicAcoustic.PhysicalResolventClearance

/-! Compact finite-panel collision relations and clearance on any fixed
list whose size exceeds the collision bound. -/

noncomputable section

open Set Filter Module
open scoped Topology ENat

namespace PeriodicAcoustic

theorem isCompact_panel_nonzero_eigenvalue_relation {ι Y H : Type*} [TopologicalSpace Y]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {P : Set Y} (hP : IsCompact P) (T : ι → Y → H →L[ℂ] H) {μ : Y → ℂ}
    (hcT : ∀ j, ContinuousOn (T j) P) (hcμ : ContinuousOn μ P)
    (hspec : ∀ p ∈ P, μ p ≠ 0 ∧ ∀ j, IsCompactOperator (T j p)) :
    IsCompact {p ∈ P | ∀ j, End.HasEigenvalue (T j p).toLinearMap (μ p)} := by
  let : CompactSpace P := isCompact_iff_compactSpace.mp hP
  let O := H →L[ℂ] H
  let Q (j : ι) (p : P) := μ p • (1 : O) - T j p
  let B := {p : P | ∀ j, ¬ IsUnit (Q j p)}
  have hc (j : ι) : Continuous (Q j) :=
    ((continuousOn_iff_continuous_domRestrict.mp hcμ).smul continuous_const).sub
      (continuousOn_iff_continuous_domRestrict.mp (hcT j))
  have hu : IsOpen {x : O | IsUnit x} := Units.isOpen (R := O)
  have hB : IsClosed B := by
    have hEq : B = ⋂ j, (Q j ⁻¹' {x : O | IsUnit x})ᶜ := by
      ext p
      simp only [B, mem_ofPred_eq, mem_iInter, mem_compl_iff, mem_preimage]
    rw [hEq]
    exact isClosed_iInter fun j => (hu.preimage (hc j)).isClosed_compl
  have he : Subtype.val '' B = {p ∈ P | ∀ j, End.HasEigenvalue (T j p).toLinearMap (μ p)} := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      obtain ⟨hne,hk⟩ := hspec q q.property
      exact ⟨q.property,fun j => (compactOperator_hasEigenvalue_iff_not_isUnit (hk j) hne).mpr (hq j)⟩
    · rintro ⟨hp,hcoll⟩
      obtain ⟨hne,hk⟩ := hspec p hp
      exact ⟨⟨p,hp⟩,fun j => (compactOperator_hasEigenvalue_iff_not_isUnit (hk j) hne).mp (hcoll j),rfl⟩
  rw [← he]
  exact hB.isCompact.image continuous_subtype_val

/-- Each energy is omitted on a neighborhood by some phase from the panel. -/
def PanelResolventWindowClearance {ι H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : ι → H →L[ℂ] H) (I : Set ℝ) (r : ℝ) : Prop :=
  ∀ E ∈ I, ∃ j, ∀ e, |e-E| < r → ¬ End.HasEigenvalue (T j).toLinearMap (shiftedResolventLabel e)

theorem PanelResolventWindowClearance.mono_radius {ι H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] {T : ι → H →L[ℂ] H} {I : Set ℝ} {r q : ℝ}
    (h : PanelResolventWindowClearance T I r) (hq : q ≤ r) :
    PanelResolventWindowClearance T I q := by
  intro E hE
  obtain ⟨j,hj⟩ := h E hE
  exact ⟨j,fun e he => hj e (he.trans_le hq)⟩

private theorem panel_label_ne_zero {E : ℝ} (hE : -1 < E) :
    shiftedResolventLabel E ≠ 0 :=
  inv_ne_zero (by exact_mod_cast (show E+1 ≠ 0 by linarith))

set_option maxHeartbeats 1600000 in
theorem eventually_panelResolventWindowClearance
    {ι X H : Type*} [TopologicalSpace X] [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (T : ι → X → H →L[ℂ] H) {x : X}
    (hcT : ∀ j, ContinuousAt (T j) x) (hT : ∀ j y, IsCompactOperator (T j y))
    {I : Set ℝ} (hI : IsCompact I) (hIpos : ∀ E ∈ I, 0 ≤ E)
    (hsep : ∀ E ∈ I, ¬ ∀ j, End.HasEigenvalue (T j x).toLinearMap (shiftedResolventLabel E)) :
    ∃ r > 0, ∀ᶠ y in 𝓝 x, PanelResolventWindowClearance (fun j => T j y) I r := by
  classical
  let O := H →L[ℂ] H
  let C (p : X × ℝ) (E : ℝ) :=
    ∃ j, ∀ e, |e-E| < p.2 → ¬ End.HasEigenvalue (T j p.1).toLinearMap (shiftedResolventLabel e)
  have hnear : ∀ᶠ p : X × ℝ in 𝓝 (x,0), ∀ E ∈ I, C p E := by
    apply hI.eventually_forall_of_forall_eventually
    intro E hE
    obtain ⟨j,hj⟩ := not_forall.mp (hsep E hE)
    have hE' : -1 < E := by linarith only [hIpos E hE]
    have hcE : ContinuousAt shiftedResolventLabel E := by
      have hn : (E : ℂ)+1 ≠ 0 := by exact_mod_cast (show E+1 ≠ 0 by linarith)
      exact (Complex.continuous_ofReal.continuousAt.add continuousAt_const).inv₀ hn
    let U (q : X × ℝ) := shiftedResolventLabel q.2 • (1 : O) - T j q.1
    have hcS : ContinuousAt (Prod.snd : X × ℝ → ℝ) (x,E) := continuousAt_snd
    have hcX : ContinuousAt (Prod.fst : X × ℝ → X) (x,E) := continuousAt_fst
    have hcQ : ContinuousAt (shiftedResolventLabel ∘ (Prod.snd : X × ℝ → ℝ)) (x,E) :=
      hcE.comp hcS
    have hcR : ContinuousAt (T j ∘ (Prod.fst : X × ℝ → X)) (x,E) :=
      (hcT j).comp hcX
    have hcOne : ContinuousAt (fun _ : X × ℝ => (1 : O)) (x,E) := continuousAt_const
    have hcU : ContinuousAt U (x,E) := (hcQ.smul hcOne).sub hcR
    have hU : IsUnit (U (x,E)) := not_not.mp fun hbad =>
      hj ((compactOperator_hasEigenvalue_iff_not_isUnit (hT j x) (panel_label_ne_zero hE')).mpr hbad)
    have hopen : IsOpen {u : O | IsUnit u} := Units.isOpen (R := O)
    obtain ⟨A,hA,B,hB,hAB⟩ := mem_nhds_prod_iff.mp (hcU.tendsto.eventually (hopen.mem_nhds hU))
    obtain ⟨r₀,hr₀,hrB⟩ := Metric.mem_nhds_iff.mp hB
    let r := min r₀ (1/2)
    have hr : 0 < r := lt_min hr₀ (by norm_num)
    let Y := (X × ℝ) × ℝ
    have hc₁ : Continuous (fun q : Y => q.1.1) := continuous_fst.comp continuous_fst
    have hc₂ : Continuous (fun q : Y => q.1.2) := continuous_snd.comp continuous_fst
    have hsmall : ∀ᶠ q : Y in 𝓝 ((x,0),E), q.1.2 ∈ Metric.ball 0 (r/2) :=
      (hc₂.continuousAt (x := ((x,0),E))).tendsto.eventually (Metric.ball_mem_nhds 0 (half_pos hr))
    have hclose : ∀ᶠ q : Y in 𝓝 ((x,0),E), q.2 ∈ Metric.ball E (r/2) :=
      (continuousAt_snd (p := ((x,0),E))).tendsto.eventually (Metric.ball_mem_nhds E (half_pos hr))
    have hdata : ∀ᶠ q : Y in 𝓝 ((x,0),E), q.1.1 ∈ A :=
      (hc₁.continuousAt (x := ((x,0),E))).tendsto.eventually hA
    filter_upwards [hdata,hsmall,hclose] with q hq hq₀ hqE
    refine ⟨j,fun e he heig => ?_⟩
    have hd₀ : q.1.2 < r/2 := by
      have hrad : q.1.2 ∈ Metric.ball (0 : ℝ) (r/2) := hq₀
      have habs : |q.1.2| < r/2 := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hrad
      exact (le_abs_self _).trans_lt habs
    have heq : dist e q.2 < r/2 := by rw [Real.dist_eq]; exact he.trans hd₀
    have heE : dist e E < r := (dist_triangle e q.2 E).trans_lt (by
      have hqE' : dist q.2 E < r/2 := Metric.mem_ball.mp hqE
      linarith only [heq,hqE'])
    have heB : e ∈ B := hrB (Metric.mem_ball.mpr (heE.trans_le (min_le_left _ _)))
    have he' : -1 < e := by
      have habs : |e-E| < r := by simpa only [Real.dist_eq] using heE
      linarith only [(abs_lt.mp habs).1,hIpos E hE,show r ≤ 1/2 from min_le_right _ _]
    exact (compactOperator_hasEigenvalue_iff_not_isUnit (hT j q.1.1) (panel_label_ne_zero he')).mp
      heig (hAB (show (q.1.1,e) ∈ A ×ˢ B from ⟨hq,heB⟩))
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_nhds_prod_iff.mp hnear
  obtain ⟨r,hr,hrB⟩ := Metric.mem_nhds_iff.mp hB
  have hrB' : r/2 ∈ B := hrB (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]
    exact half_lt_self hr)
  exact ⟨r/2,half_pos hr,(show ∀ᶠ y in 𝓝 x, y ∈ A from hA).mono fun y hy =>
    hAB (show (y,r/2) ∈ A ×ˢ B from ⟨hy,hrB'⟩)⟩

theorem uniform_panelResolventWindowClearance_of_count
    {ι X H : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (T : ι → X → ℝ → H →L[ℂ] H) {J I : Set ℝ} (hI : IsCompact I)
    (hIpos : ∀ E ∈ I, 0 ≤ E)
    (hcT : ∀ j s, s ∈ J → Continuous (fun x => T j x s))
    (hT : ∀ j x s, s ∈ J → IsCompactOperator (T j x s)) {N : ℕ}
    (hcount : ∀ x, {s | ∃ E, (s,E) ∈ J ×ˢ I ∧
      ∀ j, End.HasEigenvalue (T j x s).toLinearMap (shiftedResolventLabel E)}.encard ≤ N)
    (F : Finset ℝ) (hF : (↑F : Set ℝ) ⊆ J) (hcard : N < F.card) :
    ∃ r > 0, ∀ x, ∃ s ∈ F, PanelResolventWindowClearance (fun j => T j x s) I r := by
  classical
  by_cases hX : Nonempty X
  · have hlocal (x : X) : ∃ s ∈ F, ∃ r > 0, ∃ W : Set X, x ∈ W ∧ IsOpen W ∧
        ∀ y ∈ W, PanelResolventWindowClearance (fun j => T j y s) I r := by
      let bad := {s | ∃ E, (s,E) ∈ J ×ˢ I ∧
        ∀ j, End.HasEigenvalue (T j x s).toLinearMap (shiftedResolventLabel E)}
      have hn : ¬ (↑F : Set ℝ) ⊆ bad := by
        intro hsub
        have hC := (encard_mono hsub).trans (hcount x)
        exact (not_le_of_gt hcard) (by exact_mod_cast (show (F.card : ℕ∞) ≤ (N : ℕ∞) by
          simpa using hC))
      obtain ⟨s,hs,hsep⟩ := not_subset.mp hn
      have hsJ := hF hs
      obtain ⟨r,hr,hnear⟩ := eventually_panelResolventWindowClearance
        (fun j y => T j y s) (fun j => (hcT j s hsJ).continuousAt)
        (fun j y => hT j y s hsJ) hI hIpos (fun E hE he => hsep ⟨E,⟨hsJ,hE⟩,he⟩)
      obtain ⟨W,hW,hWo,hxW⟩ := eventually_nhds_iff.mp hnear
      exact ⟨s,hs,r,hr,W,hxW,hWo,hW⟩
    choose s hs r hr W hxW hWo hW using hlocal
    obtain ⟨G,hG⟩ := (isCompact_univ : IsCompact (univ : Set X)).elim_finite_subcover W hWo
      (fun x _ => mem_iUnion.mpr ⟨x,hxW x⟩)
    obtain ⟨x⟩ := hX
    obtain ⟨y,hy,_⟩ := mem_iUnion₂.mp (hG (mem_univ x))
    have hGne : G.Nonempty := ⟨y,hy⟩
    refine ⟨G.inf' hGne r,(Finset.lt_inf'_iff hGne).mpr (fun z _ => hr z),?_⟩
    intro z
    obtain ⟨w,hw,hzw⟩ := mem_iUnion₂.mp (hG (mem_univ z))
    exact ⟨s w,hs w,(hW w z hzw).mono_radius (Finset.inf'_le r hw)⟩
  · exact ⟨1,zero_lt_one,fun x => (hX ⟨x⟩).elim⟩

/-- A resolvent panel omitting an interval excludes weak fibre eigenvalues
at the same phase throughout that interval. -/
theorem weak_panelWindowClearance_of_panelResolventWindowClearance {ι : Type*}
    (A : Field) (hA : BoundedField A) {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a)
    (k : ι → Phase) {I : Set ℝ} {r : ℝ}
    (h : PanelResolventWindowClearance (fun j => fibreResolvent A hA a ha hell (k j)) I r) :
    ∀ E ∈ I, ∃ j, ∀ e, |e-E| < r → ¬ Present A (k j) e := by
  intro E hE
  obtain ⟨j,hj⟩ := h E hE
  refine ⟨j,fun e he hp => ?_⟩
  have hpositive := present_nonneg ha.le hA hell hp
  have hlabel : (e : ℂ)+1 ≠ 0 := by exact_mod_cast (show e+1 ≠ 0 by linarith)
  exact hj e he ((present_iff_fibreResolvent_eigenvalue A hA a ha hell (k j) e hlabel).mp hp)

end PeriodicAcoustic
