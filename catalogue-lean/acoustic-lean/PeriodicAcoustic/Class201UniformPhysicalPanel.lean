import PeriodicAcoustic.Class201PhysicalPanelNonpersistence
import PeriodicAcoustic.Class201HolomorphicPanelCount

/-! Uniform counts and finite-list clearance for a general nonnegative
principal increment with separated negative graph resolvents on a panel. -/

noncomputable section

open Set Filter Module MeasureTheory
open scoped Topology BoundedContinuousFunction ENat

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- Every energy has an interval omitted by at least one phase of the
physical panel. The energy coordinate removes the positive shift one. -/
def PanelShiftedPotentialWindowClearance {ι : Type*}
    (A : Field) (W : CellL2 →L[ℂ] CellL2) (k : ι → Phase) (I : Set ℝ) (r : ℝ) : Prop :=
  ∀ E ∈ I, ∃ j, ∀ e, |e-E| < r → ¬ PresentWithPotential A W (k j) (e+1)

set_option maxHeartbeats 4500000 in
/-- A fixed finite comparison panel gives a collision bound uniform over
measurable bases with common ellipticity and essential bounds. Each larger
finite scale list has positive uniform physical spectral clearance. -/
theorem class201_uniform_physical_panel_count_and_clearance_below
    {ι : Type*} [Fintype ι] (j₀ : ι) (B : Field) (hB : BoundedField B)
    (hBs : ∀ x i l, B x i l = B x l i) (hPSD : RealElliptic B 0) (k : ι → Phase)
    {b₀ : ℝ} (hb₀ : 0 < b₀) (R₀ : ∀ j, IncrementGraphResolvent B (k j) b₀)
    (hsep : IncrementPanelSeparates R₀)
    {a M W₀ s₀ s₁ H : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hs₀ : 0 < s₀) (hH : 0 ≤ H) :
    ∃ N : ℕ, (∀ (A : Field) (_hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
      (∀ x i l, A x i l = A x l i) → RealElliptic A a →
      (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) →
      IsSelfAdjoint W → ComplexCoercive W 1 → ‖W‖ ≤ W₀ →
      {s ∈ Icc s₀ s₁ | ∃ E ∈ Icc 0 H, ∀ j,
        PresentWithPotential (affineField A B s) W (k j) (E+1)}.encard ≤ N) ∧
      ∀ F : Finset ℝ, (↑F : Set ℝ) ⊆ Icc s₀ s₁ → N < F.card →
        ∃ r > 0, ∀ (A : Field) (_hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
          (∀ x i l, A x i l = A x l i) → RealElliptic A a →
          (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) →
          IsSelfAdjoint W → ComplexCoercive W 1 → ‖W‖ ≤ W₀ →
          ∃ s ∈ F, PanelShiftedPotentialWindowClearance (affineField A B s) W k (Icc 0 H) r := by
  let C := (H+1)/s₀+1
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨c,hc,hpersist⟩ := class201_physical_limit_panel_nonpersistence j₀ B hB hBs hPSD k
    hb₀ R₀ hsep (W₀ := W₀) ha zero_lt_one hM hC.le
  let L := Real.log s₀-1
  let R := Real.log s₁+(C+1)/c
  have hR : Real.log s₁ < R := lt_add_of_pos_right _ (div_pos (by linarith) hc)
  let K : Set ℂ := Icc (Real.exp L/2) (Real.exp R+1) ×ℂ Icc (-1 : ℝ) 1
  have hKcompact : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hK (z : ℂ) (hz : z ∈ K) : 0 ≤ z.re := (half_pos (Real.exp_pos L)).le.trans hz.1.1
  have hbox (t : ℝ) (ht : t ∈ Icc L R) : (Real.exp t : ℂ) ∈ interior K := by
    change (Real.exp t : ℂ) ∈ interior (Icc (Real.exp L/2) (Real.exp R+1) ×ℂ Icc (-1 : ℝ) 1)
    rw [Complex.interior_reProdIm,interior_Icc,interior_Icc]
    exact ⟨⟨(half_lt_self (Real.exp_pos L)).trans_le (Real.exp_le_exp.mpr ht.1),
      (Real.exp_le_exp.mpr ht.2).trans_lt (lt_add_one _)⟩,by simp⟩
  let U (j : ι) := closure (boundedPotentialAffineResolventCurves B hB (k j) K a 1 M W₀)
  have hsub (j : ι) := closure_mono (boundedPotentialAffineResolventCurves_subset B hB hPSD (k j) hK a 1 M W₀)
  have hcompact (j : ι) : IsCompact (U j) :=
    (isCompact_closure_symmetricPotentialAffineResolventCurves B hB hBs (k j) hKcompact ha zero_lt_one).of_isClosed_subset
      isClosed_closure (hsub j)
  let (j : ι) : CompactSpace (U j) := isCompact_iff_compactSpace.mp (hcompact j)
  let D := (j : ι) → U j
  let : CompactSpace D := by
    dsimp [D]
    infer_instance
  let J := Icc s₀ s₁
  let I := Icc 0 H
  let Q := J ×ˢ I
  have hQ : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hlog (s : ℝ) (hs : s ∈ J) : Real.log s ∈ Ioo L R := by
    have hp₀ : 0 < s := hs₀.trans_le hs.1
    exact ⟨(sub_lt_self _ zero_lt_one).trans_le (Real.log_le_log hs₀ hs.1),
      (Real.log_le_log hp₀ hs.2).trans_lt hR⟩
  have hJK (s : ℝ) (hs : s ∈ J) : (s : ℂ) ∈ interior K := by
    simpa only [Real.exp_log (hs₀.trans_le hs.1)] using hbox (Real.log s) (Ioo_subset_Icc_self (hlog s hs))
  let T (j : ι) (x : D) := extendBoundedCurve (x j).val
  have hcT (j : ι) (x : D) (z : ℂ) (hz : z ∈ interior K) :
      ContinuousAt (Function.uncurry (T j)) (x,z) := by
    have he : Continuous (fun p : D × ℂ => ((p.1 j).val,p.2)) :=
      (continuous_subtype_val.comp ((continuous_apply j).comp continuous_fst)).prodMk continuous_snd
    exact (continuousAt_uncurry_extendBoundedCurve (x j).val hz).tendsto.comp
      (he.continuousAt (x := (x,z))).tendsto
  have hProps (j : ι) (x : D) (s : ℝ) (hs : (s : ℂ) ∈ interior K) :=
    real_properties_potentialAffineResolventCurves_closure B hB hBs (k j) ha zero_lt_one
      (hsub j (x j).property) (interior_subset hs)
  let μ (p : ℝ × ℝ) := shiftedResolventLabel p.2
  have hμ (p : ℝ × ℝ) (hp : p ∈ Q) : ContinuousAt μ p ∧ μ p ≠ 0 := by
    have hμden : (p.2 : ℂ)+1 ≠ 0 := by exact_mod_cast (show p.2+1 ≠ 0 by linarith only [hp.2.1])
    exact ⟨((Complex.continuous_ofReal.comp continuous_snd).continuousAt.add continuousAt_const).inv₀ hμden,
      inv_ne_zero hμden⟩
  let S := {q : D × (ℝ × ℝ) | q.2 ∈ Q ∧
    ∀ j, End.HasEigenvalue (T j q.1 q.2.1).toLinearMap (μ q.2)}
  have hh : Continuous (fun w : D × (ℝ × ℝ) => (w.1,(w.2.1 : ℂ))) :=
    continuous_fst.prodMk (Complex.continuous_ofReal.comp (continuous_fst.comp continuous_snd))
  have hS : IsCompact S := by
    let Q' := (univ : Set D) ×ˢ Q
    have hS' : IsCompact {q ∈ Q' | ∀ j, End.HasEigenvalue (T j q.1 q.2.1).toLinearMap (μ q.2)} := by
      apply isCompact_panel_nonzero_eigenvalue_relation (isCompact_univ.prod hQ)
        (fun j q => T j q.1 q.2.1)
      · intro j q hq
        exact ((hcT j q.1 q.2.1 (hJK q.2.1 hq.2.1)).comp
          (f := fun w : D × (ℝ × ℝ) => (w.1,(w.2.1 : ℂ))) (hh.continuousAt (x := q))).continuousWithinAt
      · exact fun q hq => ((hμ q.2 hq.2).1.comp continuous_snd.continuousAt).continuousWithinAt
      · exact fun q hq => ⟨(hμ q.2 hq.2).2,fun j => (hProps j q.1 q.2.1 (hJK q.2.1 hq.2.1)).1⟩
    simpa only [S,Q',mem_ofPred_eq,mem_prod,mem_univ,true_and] using hS'
  have hnon (x : D) (p : ℝ × ℝ) (hp : p ∈ Q) :
      ¬ (∀ V ∈ 𝓝 (μ p), ∀ᶠ t : ℝ in 𝓝 p.1, ∃ ν ∈ V, ν ≠ 0 ∧
        ∀ j, End.HasEigenvalue (T j x t).toLinearMap ν) := by
    let t := Real.log p.1
    let E := (p.2+1)/p.1
    have hpos : 0 < p.1 := hs₀.trans_le hp.1.1
    have hEadd : p.2+1 ≤ H+1 := by linarith only [hp.2.2]
    have hE' : E ≤ (H+1)/s₀ := (div_le_div_of_nonneg_right hEadd hpos.le).trans
      (div_le_div_of_nonneg_left (by linarith) hs₀ hp.1.1)
    have hEC : E < C := hE'.trans_lt (lt_add_one _)
    have hLen : E < c * (R-t) := by
      have ht : t ≤ Real.log s₁ := Real.log_le_log hpos hp.1.2
      have hD : (C+1)/c ≤ R-t := by dsimp [R]; linarith only [ht]
      have hmul := (div_le_iff₀ hc).mp hD
      linarith only [hEC,hmul,mul_comm (R-t) c]
    have hE₀ : 1 ≤ p.2+1 := by linarith only [hp.2.1]
    have h := hpersist hK (fun j => (x j).val) (fun j => (x j).property) L R p.1 (p.2+1)
      hbox hpos (hlog p.1 hp.1) hE₀ hEC hLen
    simpa only [Complex.ofReal_add,Complex.ofReal_one,μ,shiftedResolventLabel,T] using h
  obtain ⟨N,hN⟩ := class201_uniform_panel_curve_collisions_of_nonpersistence
    T j₀ isOpen_interior hcT
    (fun j x => differentiableOn_potentialAffineResolventCurves_closure B hB hBs (k j) ha zero_lt_one
      (hsub j (x j).property))
    S hS μ (fun q hq => ⟨hJK q.2.1 hq.1.1,hμ q.2 hq.1⟩)
    (fun j x s hs => ⟨(hProps j x s hs).1,(hProps j x s hs).2.1⟩)
    (fun _ hq => hq.2) (fun q hq => hnon q.1 q.2 hq.1)
  have hcount (x : D) : {s | ∃ E, (s,E) ∈ J ×ˢ I ∧
      ∀ j, End.HasEigenvalue (T j x s).toLinearMap (shiftedResolventLabel E)}.encard ≤ N := hN x
  have hpanel (A : Field) (hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2)
      (hAs : ∀ x i l, A x i l = A x l i) (hEll : RealElliptic A a)
      (hBound : ∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M)
      (hWs : IsSelfAdjoint W) (hW : ComplexCoercive W 1) (hW₀ : ‖W‖ ≤ W₀) :
      ∃ x : D, ∀ s ∈ J, ∀ j, T j x s = complexAffineResolventWithPotential A B hA hB W (k j) s := by
    have hEll' (z : ℂ) (hz : z ∈ K) : RealElliptic (affineField A B z.re) a :=
      affineField_elliptic_of_nonneg_psd A B hEll hPSD (hK z hz)
    choose f hfMembership hf using fun j => exists_mem_symmetricPotentialAffineResolventCurves A B hA hB hAs hBs W hWs
      (k j) hKcompact ha zero_lt_one hW hEll'
    have hfD (j : ι) : f j ∈ boundedPotentialAffineResolventCurves B hB (k j) K a 1 M W₀ :=
      ⟨A,hA,W,hAs,hEll,hBound,hWs,hW,hW₀,hf j⟩
    refine ⟨fun j => ⟨f j,subset_closure (hfD j)⟩,fun s hs j => ?_⟩
    let z : K := ⟨(s : ℂ),interior_subset (hJK s hs)⟩
    exact (extendBoundedCurve_apply (f j) z).trans (hf j z)
  have hEval (A : Field) (hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2) (hEll : RealElliptic A a)
      (hW : ComplexCoercive W 1) (k' : Phase) (s : ℝ) (hs : s ∈ J) (E : ℝ) (hE : -1 < E)
      (hp : PresentWithPotential (affineField A B s) W k' (E+1)) :
      End.HasEigenvalue (complexAffineResolventWithPotential A B hA hB W k' s).toLinearMap
        (shiftedResolventLabel E) := by
    have hell : RealElliptic (affineField A B s) a :=
      affineField_elliptic_of_nonneg_psd A B hEll hPSD (hs₀.trans_le hs.1).le
    have hne : ((E+1 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (show E+1 ≠ 0 by linarith)
    have hh' := (presentWithPotential_iff_complexAffineResolvent_eigenvalue A B hA hB hBs W k' s
      (E+1) ha zero_lt_one hell hW hne).mp hp
    simpa only [Complex.ofReal_add,Complex.ofReal_one,shiftedResolventLabel] using hh'
  refine ⟨N,?_,?_⟩
  · intro A hA W hAs hEll hBound hWs hW hW₀
    obtain ⟨x,hx⟩ := hpanel A hA W hAs hEll hBound hWs hW hW₀
    refine (encard_le_encard ?_).trans (hcount x)
    rintro s ⟨hs,E,hE,hpresent⟩
    have hE₀ : -1 < E := by linarith only [hE.1]
    refine ⟨E,⟨hs,hE⟩,fun j => ?_⟩
    rw [hx s hs j]
    exact hEval A hA W hEll hW (k j) s hs E hE₀ (hpresent j)
  · intro F hF hcard
    have hTcs (j : ι) (s : ℝ) (hs : s ∈ J) : Continuous (fun x => T j x s) :=
      continuous_iff_continuousAt.mpr fun x =>
        (hcT j x s (hJK s hs)).comp (f := fun y => (y,(s : ℂ))) (continuousAt_id.prodMk continuousAt_const)
    obtain ⟨r,hr,hclear⟩ := uniform_panelResolventWindowClearance_of_count
      (fun j x (s : ℝ) => T j x s) (I := I) isCompact_Icc
      (fun E (hE : E ∈ Icc 0 H) => hE.1) hTcs
      (fun j x s hs => (hProps j x s (hJK s hs)).1) hcount F hF hcard
    let r' := min r (1/2)
    refine ⟨r',lt_min hr (by norm_num),fun A hA W hAs hEll hBound hWs hW hW₀ => ?_⟩
    obtain ⟨x,hx⟩ := hpanel A hA W hAs hEll hBound hWs hW hW₀
    obtain ⟨s,hs,hsep⟩ := hclear x
    have hsJ := hF hs
    refine ⟨s,hs,fun E hE => ?_⟩
    obtain ⟨j,hj⟩ := hsep E hE
    refine ⟨j,fun e he hp => hj e (he.trans_le (min_le_left _ _)) ?_⟩
    have he' : -1 < e := by
      linarith only [(abs_lt.mp he).1,hE.1,show r' ≤ 1/2 from min_le_right _ _]
    change End.HasEigenvalue (T j x (s : ℂ)).toLinearMap (shiftedResolventLabel e)
    rw [hx s hsJ j]
    exact hEval A hA W hEll hW (k j) s hsJ e he' hp

end PeriodicAcoustic
