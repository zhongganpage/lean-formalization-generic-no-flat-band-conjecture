import PeriodicAcoustic.PhysicalAxialPotentialNonpersistence
import PeriodicAcoustic.HolomorphicSpectralCollisionCounting
import PeriodicAcoustic.PhysicalResolventClearance

/-! Count and clearance for measurable axial families with a bounded
positive shifted potential in ordinary mass. -/

noncomputable section

open Set Filter Module MeasureTheory UnitAddTorus
open scoped Topology BoundedContinuousFunction ENat

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- Weak spectral clearance where the shifted physical fibre energy
equals the window coordinate plus one. -/
def TwoPhaseShiftedPotentialWindowClearance
    (A : Field) (W : CellL2 →L[ℂ] CellL2) (k l : Phase) (I : Set ℝ) (r : ℝ) : Prop :=
  ∀ E ∈ I, (∀ e, |e-E| < r → ¬ PresentWithPotential A W k (e+1)) ∨
    (∀ e, |e-E| < r → ¬ PresentWithPotential A W l (e+1))

set_option maxHeartbeats 3500000 in
/-- Uniform counts and finite-list clearance for bounded measurable
axial bases and bounded self-adjoint shifted potentials with floor one. -/
theorem uniform_measurable_axial_potential_count_and_clearance_below
    (j : Fin 3) {a M W₀ s₀ s₁ H : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M) (hs₀ : 0 < s₀) (hH : 0 ≤ H) :
    ∃ N : ℕ, (∀ (A : Field) (_hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
      (∀ x i l, A x i l = A x l i) → RealElliptic A a →
      (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) →
      IsSelfAdjoint W → ComplexCoercive W 1 → ‖W‖ ≤ W₀ →
      {s ∈ Icc s₀ s₁ | ∃ E ∈ Icc 0 H, PresentWithPotential (affineField A (axialStiffnessField j) s) W 0 (E+1) ∧
        PresentWithPotential (affineField A (axialStiffnessField j) s) W (axialComparisonPhase j) (E+1)}.encard ≤ N) ∧
      ∀ F : Finset ℝ, (↑F : Set ℝ) ⊆ Icc s₀ s₁ → N < F.card →
        ∃ r > 0, ∀ (A : Field) (_hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
          (∀ x i l, A x i l = A x l i) → RealElliptic A a →
          (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) →
          IsSelfAdjoint W → ComplexCoercive W 1 → ‖W‖ ≤ W₀ →
          ∃ s ∈ F, TwoPhaseShiftedPotentialWindowClearance (affineField A (axialStiffnessField j) s) W
            0 (axialComparisonPhase j) (Icc 0 H) r := by
  let c := axialPotentialLimitCommonDriftRate a 1 M W₀
  have hc : 0 < c := axialPotentialLimitCommonDriftRate_pos a 1 M W₀
  let C := (H+1)/s₀+1
  let L := Real.log s₀-1
  let R := Real.log s₁+(C+1)/c
  have hC : 0 < C := by dsimp [C]; positivity
  have hR : Real.log s₁ < R := lt_add_of_pos_right _ (div_pos (by linarith) hc)
  let K : Set ℂ := Icc (Real.exp L/2) (Real.exp R+1) ×ℂ Icc (-1 : ℝ) 1
  have hKcompact : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hK (z : ℂ) (hz : z ∈ K) : 0 ≤ z.re := (half_pos (Real.exp_pos L)).le.trans hz.1.1
  have hbox (t : ℝ) (ht : t ∈ Icc L R) : (Real.exp t : ℂ) ∈ interior K := by
    change (Real.exp t : ℂ) ∈ interior (Icc (Real.exp L/2) (Real.exp R+1) ×ℂ Icc (-1 : ℝ) 1)
    rw [Complex.interior_reProdIm,interior_Icc,interior_Icc]
    exact ⟨⟨(half_lt_self (Real.exp_pos L)).trans_le (Real.exp_le_exp.mpr ht.1),
      (Real.exp_le_exp.mpr ht.2).trans_lt (lt_add_one _)⟩,by simp⟩
  let B := axialStiffnessField j
  let hB := axialStiffnessField_bounded j
  let hBs := axialStiffnessField_symmetric j
  let k := axialComparisonPhase j
  let D := closure (boundedAxialPotentialResolventCurves j 0 K a 1 M W₀) ×ˢ
    closure (boundedAxialPotentialResolventCurves j k K a 1 M W₀)
  have hsub (q : Phase) := closure_mono (boundedAxialPotentialResolventCurves_subset j q hK a 1 M W₀)
  have hcompact (q : Phase) : IsCompact (closure (boundedAxialPotentialResolventCurves j q K a 1 M W₀)) :=
    (isCompact_closure_symmetricPotentialAffineResolventCurves B hB hBs q hKcompact ha zero_lt_one).of_isClosed_subset
      isClosed_closure (hsub q)
  have hD : IsCompact D := (hcompact 0).prod (hcompact k)
  let : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let J := Icc s₀ s₁
  let I := Icc 0 H
  let P := J ×ˢ I
  have hP : IsCompact P := isCompact_Icc.prod isCompact_Icc
  have hlog (s : ℝ) (hs : s ∈ J) : Real.log s ∈ Ioo L R := by
    have hp₀ : 0 < s := hs₀.trans_le hs.1
    exact ⟨(sub_lt_self _ zero_lt_one).trans_le (Real.log_le_log hs₀ hs.1),
      (Real.log_le_log hp₀ hs.2).trans_lt hR⟩
  have hJK (s : ℝ) (hs : s ∈ J) : (s : ℂ) ∈ interior K := by
    simpa only [Real.exp_log (hs₀.trans_le hs.1)] using hbox (Real.log s) (Ioo_subset_Icc_self (hlog s hs))
  let T (x : D) := extendBoundedCurve x.1.1
  let U (x : D) := extendBoundedCurve x.1.2
  have hcT (x : D) (z : ℂ) (hz : z ∈ interior K) : ContinuousAt (Function.uncurry T) (x,z) := by
    have he : Continuous (fun p : D × ℂ => (p.1.1.1,p.2)) :=
      (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd
    exact (continuousAt_uncurry_extendBoundedCurve x.1.1 hz).tendsto.comp
      (he.continuousAt (x := (x,z))).tendsto
  have hcU (x : D) (z : ℂ) (hz : z ∈ interior K) : ContinuousAt (Function.uncurry U) (x,z) := by
    have he : Continuous (fun p : D × ℂ => (p.1.1.2,p.2)) :=
      (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd
    exact (continuousAt_uncurry_extendBoundedCurve x.1.2 hz).tendsto.comp
      (he.continuousAt (x := (x,z))).tendsto
  have hPropsT (x : D) (s : ℝ) (hs : s ∈ J) :=
    real_properties_potentialAffineResolventCurves_closure B hB hBs 0 ha zero_lt_one
      (hsub 0 x.property.1) (interior_subset (hJK s hs))
  have hPropsU (x : D) (s : ℝ) (hs : s ∈ J) :=
    real_properties_potentialAffineResolventCurves_closure B hB hBs k ha zero_lt_one
      (hsub k x.property.2) (interior_subset (hJK s hs))
  let μ (p : ℝ × ℝ) := shiftedResolventLabel p.2
  have hEpos (p : ℝ × ℝ) (hp : p ∈ P) : 0 < p.2+1 := by linarith only [hp.2.1]
  have hμden (p : ℝ × ℝ) (hp : p ∈ P) : (p.2 : ℂ)+1 ≠ 0 := by
    exact_mod_cast (hEpos p hp).ne'
  have hμ (p : ℝ × ℝ) (hp : p ∈ P) : ContinuousAt μ p ∧ μ p ≠ 0 :=
    ⟨((Complex.continuous_ofReal.comp continuous_snd).continuousAt.add continuousAt_const).inv₀ (hμden p hp),
      inv_ne_zero (hμden p hp)⟩
  let S := {q : D × (ℝ × ℝ) | q.2 ∈ P ∧
    End.HasEigenvalue (T q.1 q.2.1).toLinearMap (μ q.2) ∧
    End.HasEigenvalue (U q.1 q.2.1).toLinearMap (μ q.2)}
  have hh : Continuous (fun w : D × (ℝ × ℝ) => (w.1,(w.2.1 : ℂ))) :=
    continuous_fst.prodMk (Complex.continuous_ofReal.comp (continuous_fst.comp continuous_snd))
  have hS : IsCompact S := by
    let Q := (univ : Set D) ×ˢ P
    have hS' : IsCompact {q ∈ Q | End.HasEigenvalue (T q.1 q.2.1).toLinearMap (μ q.2) ∧
      End.HasEigenvalue (U q.1 q.2.1).toLinearMap (μ q.2)} := by
      apply isCompact_common_nonzero_eigenvalue_relation (isCompact_univ.prod hP)
      · intro q hq
        exact ((hcT q.1 q.2.1 (hJK q.2.1 hq.2.1)).comp
          (f := fun w : D × (ℝ × ℝ) => (w.1,(w.2.1 : ℂ))) (hh.continuousAt (x := q))).continuousWithinAt
      · intro q hq
        exact ((hcU q.1 q.2.1 (hJK q.2.1 hq.2.1)).comp
          (f := fun w : D × (ℝ × ℝ) => (w.1,(w.2.1 : ℂ))) (hh.continuousAt (x := q))).continuousWithinAt
      · exact fun q hq => ((hμ q.2 hq.2).1.comp continuous_snd.continuousAt).continuousWithinAt
      · exact fun q hq => ⟨(hμ q.2 hq.2).2,(hPropsT q.1 q.2.1 hq.2.1).1,(hPropsU q.1 q.2.1 hq.2.1).1⟩
    simpa only [S,Q,mem_ofPred_eq,mem_prod,mem_univ,true_and] using hS'
  have hnon (x : D) (p : ℝ × ℝ) (hp : p ∈ P) :
      ¬ (∀ V ∈ 𝓝 (μ p), ∀ᶠ t : ℝ in 𝓝 p.1, ∃ ν ∈ V, ν ≠ 0 ∧
        End.HasEigenvalue (T x t).toLinearMap ν ∧ End.HasEigenvalue (U x t).toLinearMap ν) := by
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
    have h := axial_limit_potential_nonpersistence_of_finite_corridor j hK ha zero_lt_one hM
      x.property.1 x.property.2 hbox hpos (hlog p.1 hp.1) hE₀ hEC hLen
    simpa only [Complex.ofReal_add,Complex.ofReal_one,μ,shiftedResolventLabel,T,U] using h
  obtain ⟨N,hN⟩ := uniform_common_eigenvalue_projection_encard_le_of_holomorphic_curves
    T U isOpen_interior hcT hcU
    (fun x => differentiableOn_potentialAffineResolventCurves_closure B hB hBs 0 ha zero_lt_one (hsub 0 x.property.1))
    (fun x => differentiableOn_potentialAffineResolventCurves_closure B hB hBs k ha zero_lt_one (hsub k x.property.2))
    S hS μ (fun q hq => ⟨hJK q.2.1 hq.1.1,hμ q.2 hq.1⟩)
    (fun q hq => ⟨(hPropsT q.1 q.2.1 hq.1.1).1,(hPropsU q.1 q.2.1 hq.1.1).1,
      (hPropsT q.1 q.2.1 hq.1.1).2.1,(hPropsU q.1 q.2.1 hq.1.1).2.1⟩)
    (fun _ hq => hq.2) (fun q hq => hnon q.1 q.2 hq.1)
  have hcount (x : D) : {s | ∃ E, (s,E) ∈ J ×ˢ I ∧
      End.HasEigenvalue (T x s).toLinearMap (shiftedResolventLabel E) ∧
      End.HasEigenvalue (U x s).toLinearMap (shiftedResolventLabel E)}.encard ≤ N := hN x
  have hpair (A : Field) (hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2)
      (hAs : ∀ x i l, A x i l = A x l i) (hEll : RealElliptic A a)
      (hBound : ∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M)
      (hWs : IsSelfAdjoint W) (hW : ComplexCoercive W 1) (hW₀ : ‖W‖ ≤ W₀) :
      ∃ x : D, ∀ s ∈ J, T x s = complexAffineResolventWithPotential A B hA hB W 0 s ∧
        U x s = complexAffineResolventWithPotential A B hA hB W k s := by
    have hEll' (z : ℂ) (hz : z ∈ K) : RealElliptic (affineField A B z.re) a :=
      axial_add_nonneg_elliptic A hEll j (hK z hz)
    obtain ⟨f,_,hf⟩ := exists_mem_symmetricPotentialAffineResolventCurves A B hA hB hAs hBs W hWs
      0 hKcompact ha zero_lt_one hW hEll'
    obtain ⟨g,_,hg⟩ := exists_mem_symmetricPotentialAffineResolventCurves A B hA hB hAs hBs W hWs
      k hKcompact ha zero_lt_one hW hEll'
    have hfD : f ∈ boundedAxialPotentialResolventCurves j 0 K a 1 M W₀ :=
      ⟨A,hA,W,hAs,hEll,hBound,hWs,hW,hW₀,hf⟩
    have hgD : g ∈ boundedAxialPotentialResolventCurves j k K a 1 M W₀ :=
      ⟨A,hA,W,hAs,hEll,hBound,hWs,hW,hW₀,hg⟩
    refine ⟨⟨(f,g),⟨subset_closure hfD,subset_closure hgD⟩⟩,fun s hs => ?_⟩
    let z : K := ⟨(s : ℂ),interior_subset (hJK s hs)⟩
    exact ⟨(extendBoundedCurve_apply f z).trans (hf z),(extendBoundedCurve_apply g z).trans (hg z)⟩
  have hEval (A : Field) (hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2) (hEll : RealElliptic A a)
      (hW : ComplexCoercive W 1) (k' : Phase) (s : ℝ) (hs : s ∈ J) (E : ℝ) (hE : -1 < E)
      (hp : PresentWithPotential (affineField A B s) W k' (E+1)) :
      End.HasEigenvalue (complexAffineResolventWithPotential A B hA hB W k' s).toLinearMap
        (shiftedResolventLabel E) := by
    have hell : RealElliptic (affineField A B s) a :=
      axial_add_nonneg_elliptic A hEll j (hs₀.trans_le hs.1).le
    have hne : ((E+1 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (show E+1 ≠ 0 by linarith)
    have hh' := (presentWithPotential_iff_complexAffineResolvent_eigenvalue A B hA hB hBs W k' s
      (E+1) ha zero_lt_one hell hW hne).mp hp
    simpa only [Complex.ofReal_add,Complex.ofReal_one,shiftedResolventLabel] using hh'
  refine ⟨N,?_,?_⟩
  · intro A hA W hAs hEll hBound hWs hW hW₀
    obtain ⟨x,hx⟩ := hpair A hA W hAs hEll hBound hWs hW hW₀
    refine (encard_le_encard ?_).trans (hcount x)
    rintro s ⟨hs,E,hE,h₀,h₁⟩
    have hE₀ : -1 < E := by linarith only [hE.1]
    refine ⟨E,⟨hs,hE⟩,?_⟩
    rw [(hx s hs).1,(hx s hs).2]
    exact ⟨hEval A hA W hEll hW 0 s hs E hE₀ h₀,hEval A hA W hEll hW k s hs E hE₀ h₁⟩
  · intro F hF hcard
    have hTcs (s : ℝ) (hs : s ∈ J) : Continuous (fun x => T x s) :=
      continuous_iff_continuousAt.mpr fun x =>
        (hcT x s (hJK s hs)).comp (f := fun y => (y,(s : ℂ))) (continuousAt_id.prodMk continuousAt_const)
    have hUcs (s : ℝ) (hs : s ∈ J) : Continuous (fun x => U x s) :=
      continuous_iff_continuousAt.mpr fun x =>
        (hcU x s (hJK s hs)).comp (f := fun y => (y,(s : ℂ))) (continuousAt_id.prodMk continuousAt_const)
    obtain ⟨r,hr,hclear⟩ := uniform_resolvent_windowClearance_of_count
      (fun x (s : ℝ) => T x s) (fun x (s : ℝ) => U x s) isCompact_Icc
      (fun E (hE : E ∈ Icc 0 H) => hE.1) hTcs hUcs
      (fun x s hs => (hPropsT x s hs).1) (fun x s hs => (hPropsU x s hs).1) hcount F hF hcard
    let r' := min r (1/2)
    refine ⟨r',lt_min hr (by norm_num),fun A hA W hAs hEll hBound hWs hW hW₀ => ?_⟩
    obtain ⟨x,hx⟩ := hpair A hA W hAs hEll hBound hWs hW hW₀
    obtain ⟨s,hs,hsep⟩ := hclear x
    have hsJ := hF hs
    rw [(hx s hsJ).1,(hx s hsJ).2] at hsep
    refine ⟨s,hs,fun E hE => ?_⟩
    have he' (e : ℝ) (he : |e-E| < r') : -1 < e := by
      linarith only [(abs_lt.mp he).1,hE.1,show r' ≤ 1/2 from min_le_right _ _]
    exact (hsep E hE).imp
      (fun hk e he hp => hk e (he.trans_le (min_le_left _ _)) (hEval A hA W hEll hW 0 s hsJ e (he' e he) hp))
      (fun hl e he hp => hl e (he.trans_le (min_le_left _ _)) (hEval A hA W hEll hW k s hsJ e (he' e he) hp))

end PeriodicAcoustic
