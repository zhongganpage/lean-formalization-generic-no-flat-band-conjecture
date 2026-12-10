import PeriodicAcoustic.CompactResolventCollisions
import PeriodicAcoustic.CompactAdjustmentPanel

/-! Finite-list spectral clearance on a compact family of pairs of
physical reference resolvents. -/

noncomputable section

open Set Filter Module
open scoped Topology BoundedContinuousFunction ENat

namespace PeriodicAcoustic

/-- The reference-resolvent label of an energy, with reference energy −1. -/
def shiftedResolventLabel (E : ℝ) : ℂ := ((E : ℂ)+1)⁻¹

private theorem shiftedResolventLabel_ne_zero {E : ℝ} (hE : -1 < E) :
    shiftedResolventLabel E ≠ 0 :=
  inv_ne_zero (by exact_mod_cast (show E+1 ≠ 0 by linarith))

private theorem continuousAt_shiftedResolventLabel {E : ℝ} (hE : -1 < E) :
    ContinuousAt shiftedResolventLabel E := by
  have h : (E : ℂ)+1 ≠ 0 := by exact_mod_cast (show E+1 ≠ 0 by linarith)
  exact (Complex.continuous_ofReal.continuousAt.add continuousAt_const).inv₀ h

/-- At every energy in the window, at least one phase omits an entire
open interval of the stated radius in the energy variable. -/
def TwoResolventWindowClearance {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T U : H →L[ℂ] H) (I : Set ℝ) (r : ℝ) : Prop :=
  ∀ E ∈ I, (∀ e, |e-E| < r → ¬ End.HasEigenvalue T.toLinearMap (shiftedResolventLabel e)) ∨
    (∀ e, |e-E| < r → ¬ End.HasEigenvalue U.toLinearMap (shiftedResolventLabel e))

theorem TwoResolventWindowClearance.mono_radius
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {T U : H →L[ℂ] H} {I : Set ℝ} {r q : ℝ}
    (h : TwoResolventWindowClearance T U I r) (hq : q ≤ r) :
    TwoResolventWindowClearance T U I q :=
  fun E hE => (h E hE).imp (fun hT e he => hT e (he.trans_le hq)) (fun hU e he => hU e (he.trans_le hq))

private theorem eventually_isUnit_shifted_resolventPencil
    {Y H : Type*} [TopologicalSpace Y] [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {R : Y → H →L[ℂ] H} {e : Y → ℝ} {p : Y}
    (hcR : ContinuousAt R p) (hce : ContinuousAt e p) (he : -1 < e p)
    (hp : IsUnit (shiftedResolventLabel (e p) • (1 : H →L[ℂ] H) - R p)) :
    ∀ᶠ q in 𝓝 p, IsUnit (shiftedResolventLabel (e q) • (1 : H →L[ℂ] H) - R q) := by
  let P (q : Y) := shiftedResolventLabel (e q) • (1 : H →L[ℂ] H) - R q
  have hlabel : ContinuousAt (shiftedResolventLabel ∘ e) p :=
    (continuousAt_shiftedResolventLabel he).comp hce
  have hcP : ContinuousAt P p := (hlabel.smul continuousAt_const).sub hcR
  have hunit : IsOpen {V : H →L[ℂ] H | IsUnit V} := Units.isOpen (R := H →L[ℂ] H)
  exact hcP.tendsto.eventually (hunit.mem_nhds hp)

set_option maxHeartbeats 800000 in
/-- A separated pair at one point has positive clearance on a compact
energy window, uniformly for all sufficiently nearby pairs. -/
theorem eventually_twoResolventWindowClearance
    {X H : Type*} [TopologicalSpace X] [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (T U : X → H →L[ℂ] H) {x : X}
    (hTc : ContinuousAt T x) (hUc : ContinuousAt U x)
    (hT : ∀ y, IsCompactOperator (T y)) (hU : ∀ y, IsCompactOperator (U y))
    {I : Set ℝ} (hI : IsCompact I) (hIpos : ∀ E ∈ I, 0 ≤ E)
    (hsep : ∀ E ∈ I, ¬ (End.HasEigenvalue (T x).toLinearMap (shiftedResolventLabel E) ∧
      End.HasEigenvalue (U x).toLinearMap (shiftedResolventLabel E))) :
    ∃ r > 0, ∀ᶠ y in 𝓝 x, TwoResolventWindowClearance (T y) (U y) I r := by
  classical
  let O := H →L[ℂ] H
  let P (p : X × (ℝ × ℝ)) (E : ℝ) :=
    IsUnit (shiftedResolventLabel (E+p.2.1) • (1 : O) - T p.1) ∨
      IsUnit (shiftedResolventLabel (E+p.2.2) • (1 : O) - U p.1)
  have hnear : ∀ᶠ p : X × (ℝ × ℝ) in 𝓝 (x,(0,0)), ∀ E ∈ I, P p E := by
    apply hI.eventually_forall_of_forall_eventually
    intro E hE
    have hE' : -1 < E := by linarith only [hIpos E hE]
    have hstable (R : X → O) (hRc : ContinuousAt R x) (hR : IsCompactOperator (R x))
        (q : X × (ℝ × ℝ) → ℝ) (hqc : Continuous q) (hq : q (x,(0,0)) = 0)
        (hno : ¬ End.HasEigenvalue (R x).toLinearMap (shiftedResolventLabel E)) :
        ∀ᶠ p : (X × (ℝ × ℝ)) × ℝ in 𝓝 ((x,(0,0)),E),
          IsUnit (shiftedResolventLabel (p.2+q p.1) • (1 : O) - R p.1.1) := by
      let e (p : (X × (ℝ × ℝ)) × ℝ) := p.2+q p.1
      let J (p : (X × (ℝ × ℝ)) × ℝ) := p.1.1
      have hshift : Continuous e :=
        continuous_snd.add (hqc.comp continuous_fst)
      have hbaseMap : Continuous J :=
        continuous_fst.comp continuous_fst
      have hRc' : ContinuousAt (R ∘ J) ((x,(0,0)),E) := by
        have hR₀ : ContinuousAt R (J ((x,(0,0)),E)) := hRc
        exact hR₀.comp hbaseMap.continuousAt
      have hE0 : e ((x,(0,0)),E) = E := by simp only [e,hq,add_zero]
      have hbase : IsUnit (shiftedResolventLabel E • (1 : O) - R x) := not_not.mp
        fun hbad => hno ((compactOperator_hasEigenvalue_iff_not_isUnit hR (shiftedResolventLabel_ne_zero hE')).mpr hbad)
      apply eventually_isUnit_shifted_resolventPencil (p := ((x,(0,0)),E)) (R := R ∘ J) (e := e)
        hRc' hshift.continuousAt
      · rwa [hE0]
      · rw [hE0]
        exact hbase
    rcases not_and_or.mp (hsep E hE) with h | h
    · exact (hstable T hTc (hT x) (fun p => p.2.1) (continuous_fst.comp continuous_snd) rfl h).mono
        fun _ hp => Or.inl hp
    · exact (hstable U hUc (hU x) (fun p => p.2.2) (continuous_snd.comp continuous_snd) rfl h).mono
        fun _ hp => Or.inr hp
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_nhds_prod_iff.mp hnear
  obtain ⟨D₀,hD₀,D₁,hD₁,hD⟩ := mem_nhds_prod_iff.mp hB
  obtain ⟨r₀,hr₀,h₀⟩ := Metric.mem_nhds_iff.mp hD₀
  obtain ⟨r₁,hr₁,h₁⟩ := Metric.mem_nhds_iff.mp hD₁
  let r := min (min r₀ r₁) (1/2)
  have hr : 0 < r := lt_min (lt_min hr₀ hr₁) (by norm_num)
  have hsmall : r ≤ 1/2 := min_le_right _ _
  refine ⟨r,hr,?_⟩
  filter_upwards [show ∀ᶠ y in 𝓝 x, y ∈ A from hA] with y hy
  intro E hE
  by_contra hbad
  push Not at hbad
  obtain ⟨⟨e₀,he₀,hp₀⟩,⟨e₁,he₁,hp₁⟩⟩ := hbad
  have ilo (e : ℝ) (he : |e-E| < r) : -1 < e := by
    linarith only [(abs_lt.mp he).1, hIpos E hE, hsmall]
  have hd₀ : e₀-E ∈ D₀ := h₀ (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact he₀.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hd₁ : e₁-E ∈ D₁ := h₁ (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact he₁.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have htest := hAB (show (y,(e₀-E,e₁-E)) ∈ A ×ˢ B from ⟨hy,hD ⟨hd₀,hd₁⟩⟩) E hE
  change P (y,(e₀-E,e₁-E)) E at htest
  simp only [P,show E+(e₀-E)=e₀ by ring,show E+(e₁-E)=e₁ by ring] at htest
  exact htest.elim ((compactOperator_hasEigenvalue_iff_not_isUnit (hT y)
    (shiftedResolventLabel_ne_zero (ilo e₀ he₀))).mp hp₀)
    ((compactOperator_hasEigenvalue_iff_not_isUnit (hU y)
      (shiftedResolventLabel_ne_zero (ilo e₁ he₁))).mp hp₁)

/-- A count bound valid on a compact family allows any longer finite
list. One radius works on the whole family, with the chosen member of
the list allowed to depend on the pair. -/
theorem uniform_resolvent_windowClearance_of_count
    {X H : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (T U : X → ℝ → H →L[ℂ] H) {J I : Set ℝ} (hI : IsCompact I)
    (hIpos : ∀ E ∈ I, 0 ≤ E)
    (hTc : ∀ s ∈ J, Continuous (fun x => T x s))
    (hUc : ∀ s ∈ J, Continuous (fun x => U x s))
    (hT : ∀ x s, s ∈ J → IsCompactOperator (T x s))
    (hU : ∀ x s, s ∈ J → IsCompactOperator (U x s))
    {N : ℕ}
    (hcount : ∀ x, {s | ∃ E, (s,E) ∈ J ×ˢ I ∧
      End.HasEigenvalue (T x s).toLinearMap (shiftedResolventLabel E) ∧
      End.HasEigenvalue (U x s).toLinearMap (shiftedResolventLabel E)}.encard ≤ N)
    (F : Finset ℝ) (hF : (↑F : Set ℝ) ⊆ J) (hcard : N < F.card) :
    ∃ r > 0, ∀ x, ∃ s ∈ F, TwoResolventWindowClearance (T x s) (U x s) I r := by
  classical
  by_cases hX : Nonempty X
  · have hlocal (x : X) : ∃ s ∈ F, ∃ r > 0, ∃ W : Set X, x ∈ W ∧ IsOpen W ∧
        ∀ y ∈ W, TwoResolventWindowClearance (T y s) (U y s) I r := by
      let bad := {s | ∃ E, (s,E) ∈ J ×ˢ I ∧
        End.HasEigenvalue (T x s).toLinearMap (shiftedResolventLabel E) ∧
        End.HasEigenvalue (U x s).toLinearMap (shiftedResolventLabel E)}
      have hn : ¬ (↑F : Set ℝ) ⊆ bad := by
        intro hsub
        have hC := (encard_mono hsub).trans (hcount x)
        exact (not_le_of_gt hcard) (by exact_mod_cast (show (F.card : ℕ∞) ≤ (N : ℕ∞) by
          simpa using hC))
      obtain ⟨s,hs,hsep⟩ := not_subset.mp hn
      have hsJ := hF hs
      obtain ⟨r,hr,hnear⟩ := eventually_twoResolventWindowClearance
        (fun y => T y s) (fun y => U y s) (hTc s hsJ).continuousAt (hUc s hsJ).continuousAt
        (fun y => hT y s hsJ) (fun y => hU y s hsJ) hI hIpos
        (fun E hE he => hsep ⟨E,⟨hsJ,hE⟩,he⟩)
      obtain ⟨W,hW,hWo,hxW⟩ := eventually_nhds_iff.mp hnear
      exact ⟨s,hs,r,hr,W,hxW,hWo,hW⟩
    choose s hs r hr W hxW hWo hW using hlocal
    obtain ⟨C,hC⟩ := (isCompact_univ : IsCompact (univ : Set X)).elim_finite_subcover W hWo
      (fun x _ => mem_iUnion.mpr ⟨x,hxW x⟩)
    obtain ⟨x⟩ := hX
    obtain ⟨y,hy,_⟩ := mem_iUnion₂.mp (hC (mem_univ x))
    have hCne : C.Nonempty := ⟨y,hy⟩
    refine ⟨C.inf' hCne r, (Finset.lt_inf'_iff hCne).mpr fun z _ => hr z, ?_⟩
    intro z
    obtain ⟨w,hw,hzw⟩ := mem_iUnion₂.mp (hC (mem_univ z))
    exact ⟨s w,hs w,(hW w z hzw).mono_radius (Finset.inf'_le r hw)⟩
  · exact ⟨1,zero_lt_one,fun x => (hX ⟨x⟩).elim⟩

/-- The finite-list clearance theorem for a compact set of paired physical
curves. Its count hypothesis is the output of compact collision counting. -/
theorem uniform_physical_curve_windowClearance_of_count
    (B : Field) (hB : BoundedField B) (hBs : ∀ x i j, B x i j = B x j i) (k l : Phase)
    {K : Set ℂ} {a : ℝ} (ha : 0 < a)
    {D : Set ((K →ᵇ (CellL2 →L[ℂ] CellL2)) × (K →ᵇ (CellL2 →L[ℂ] CellL2)))}
    (hD : IsCompact D) (hDsub : D ⊆ closure (symmetricAffineResolventCurves B hB k K a) ×ˢ
      closure (symmetricAffineResolventCurves B hB l K a))
    {J I : Set ℝ} (hI : IsCompact I) (hIpos : ∀ E ∈ I, 0 ≤ E)
    (hJK : ∀ s ∈ J, (s : ℂ) ∈ K) {N : ℕ}
    (hcount : ∀ x : D, {s | ∃ E, (s,E) ∈ J ×ˢ I ∧
      End.HasEigenvalue (extendBoundedCurve x.1.1 s).toLinearMap (shiftedResolventLabel E) ∧
      End.HasEigenvalue (extendBoundedCurve x.1.2 s).toLinearMap (shiftedResolventLabel E)}.encard ≤ N)
    (F : Finset ℝ) (hF : (↑F : Set ℝ) ⊆ J) (hcard : N < F.card) :
    ∃ r > 0, ∀ x : D, ∃ s ∈ F,
      TwoResolventWindowClearance (extendBoundedCurve x.1.1 s) (extendBoundedCurve x.1.2 s) I r := by
  let : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let T (x : D) (s : ℝ) := extendBoundedCurve x.1.1 (s : ℂ)
  let U (x : D) (s : ℝ) := extendBoundedCurve x.1.2 (s : ℂ)
  apply uniform_resolvent_windowClearance_of_count T U hI hIpos ?_ ?_ ?_ ?_ hcount F hF hcard
  · intro s hs
    let z : K := ⟨(s : ℂ),hJK s hs⟩
    have he : (fun x : D => T x s) = fun x => x.1.1 z :=
      funext fun x => extendBoundedCurve_apply x.1.1 z
    rw [he]
    exact (continuous_fst.comp continuous_subtype_val).eval_const z
  · intro s hs
    let z : K := ⟨(s : ℂ),hJK s hs⟩
    have he : (fun x : D => U x s) = fun x => x.1.2 z :=
      funext fun x => extendBoundedCurve_apply x.1.2 z
    rw [he]
    exact (continuous_snd.comp continuous_subtype_val).eval_const z
  · exact fun x s hs =>
      (real_properties_extendBoundedCurve_of_symmetricAffineResolventCurves_closure B hB hBs k ha
        (hDsub x.property).1 (hJK s hs)).1
  · exact fun x s hs =>
      (real_properties_extendBoundedCurve_of_symmetricAffineResolventCurves_closure B hB hBs l ha
        (hDsub x.property).2 (hJK s hs)).1

/-- Positive spectral clearance for the actual reference resolvents
excludes weak physical eigenvalues in the same energy intervals. -/
theorem twoPhaseWindowClearance_of_twoResolventWindowClearance
    (A : Field) (hA : BoundedField A) {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a)
    (k l : Phase) {I : Set ℝ} {r : ℝ}
    (h : TwoResolventWindowClearance (fibreResolvent A hA a ha hell k)
      (fibreResolvent A hA a ha hell l) I r) :
    TwoPhaseWindowClearance A k l I r := by
  have hpres (j : Phase) (e : ℝ) (he : Present A j e) :
      End.HasEigenvalue (fibreResolvent A hA a ha hell j).toLinearMap (shiftedResolventLabel e) := by
    have hp := present_nonneg ha.le hA hell he
    have hn : (e : ℂ)+1 ≠ 0 := by exact_mod_cast (show e+1 ≠ 0 by linarith)
    exact (present_iff_fibreResolvent_eigenvalue A hA a ha hell j e hn).mp he
  exact fun E hE => (h E hE).imp
    (fun hk e he hp => hk e he (hpres k e hp)) (fun hl e he hp => hl e he (hpres l e hp))

end PeriodicAcoustic
