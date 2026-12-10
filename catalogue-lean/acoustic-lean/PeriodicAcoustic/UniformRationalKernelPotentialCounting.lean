import PeriodicAcoustic.PhysicalConstantPotentialLimitDrift
import PeriodicAcoustic.UniformMeasurableAxialPotentialCounting
import PeriodicAcoustic.UniformPhysicalNearCollisionCover

/-! Uniform physical counts and clearance on bounded energy windows for real
constant positive semidefinite increments with rational kernel. -/

noncomputable section

open Set Filter Module MeasureTheory UnitAddTorus Matrix
open scoped Topology BoundedContinuousFunction ENat
namespace PeriodicAcoustic
attribute [local instance] circleHaarMeasureSpace

private theorem shifted_energy_nonneg_of_resolvent_norm {T : CellL2 →L[ℂ] CellL2}
    (hT : ‖T‖ ≤ 1) {e : ℝ} (he : -1 < e)
    (hν : End.HasEigenvalue T.toLinearMap (shiftedResolventLabel e)) : 0 ≤ e := by
  obtain ⟨u,hu,hu₀⟩ := hν.exists_hasEigenvector
  have hvec : T u = shiftedResolventLabel e • u := End.mem_eigenspace_iff.mp hu
  have hmul := (T.le_opNorm u).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg u))
  rw [hvec, norm_smul] at hmul
  have hlabel := (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hu₀)).mp hmul
  have he' : 0 < e + 1 := by linarith
  have hn : ‖shiftedResolventLabel e‖ = (e+1)⁻¹ := by
    rw [shiftedResolventLabel, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_inv,
      Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr he').le]
  have hdiv : 1 / (e+1) ≤ 1 := by simpa only [one_div, hn] using hlabel
  have hle := (div_le_iff₀ he').mp hdiv
  linarith only [hle]

set_option maxHeartbeats 5100000 in
/-- A separated phase pair works on every compact positive adjustment
interval and bounded shifted energy window, uniformly over the indicated
bounded measurable bases and positive shifted potentials. It gives a
uniform collision count, finite-list clearance, and a power-law bound for
the measure of poorly clearing adjustments. -/
theorem uniform_constant_potential_count_clearance_and_nearCollision_below_of_gap
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.PosSemidef) (k₀ k : Phase)
    (hsep : ∀ K : Set ℝ, IsCompact K → ∃ δ > 0, ∀ E ∈ K,
      eitherSpectralGap (range (constantModeEnergy Q k₀)) (range (constantModeEnergy Q k)) E δ)
    {a M W₀ s₀ s₁ H : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hs₀ : 0 < s₀) (hH : 0 ≤ H) :
    (∃ N : ℕ, (∀ (A : Field) (_hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
      (∀ x i l, A x i l = A x l i) → RealElliptic A a →
      (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) →
      IsSelfAdjoint W → ComplexCoercive W 1 → ‖W‖ ≤ W₀ →
      {s ∈ Icc s₀ s₁ | ∃ E ∈ Icc 0 H, PresentWithPotential (affineField A (constantIncrementField Q hQ) s) W k₀ (E+1) ∧
        PresentWithPotential (affineField A (constantIncrementField Q hQ) s) W k (E+1)}.encard ≤ N) ∧
      ∀ F : Finset ℝ, (↑F : Set ℝ) ⊆ Icc s₀ s₁ → N < F.card →
        ∃ r > 0, ∀ (A : Field) (_hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
          (∀ x i l, A x i l = A x l i) → RealElliptic A a →
          (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) →
          IsSelfAdjoint W → ComplexCoercive W 1 → ‖W‖ ≤ W₀ →
          ∃ s ∈ F, TwoPhaseShiftedPotentialWindowClearance (affineField A (constantIncrementField Q hQ) s) W
            k₀ k (Icc 0 H) r) ∧
    ∃ C γ δ : ℝ, 0 < C ∧ 0 < γ ∧ 0 < δ ∧
      ∀ (A : Field) (_hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
        (∀ x i l, A x i l = A x l i) → RealElliptic A a →
        (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) →
        IsSelfAdjoint W → ComplexCoercive W 1 → ‖W‖ ≤ W₀ →
        ∀ ε ∈ Ioo 0 δ,
          volume {s ∈ Icc s₀ s₁ | ¬ TwoPhaseShiftedPotentialWindowClearance
            (affineField A (constantIncrementField Q hQ) s) W k₀ k (Icc 0 H) ε} ≤
            ENNReal.ofReal (C*ε^γ) := by
  let C := (H+1)/s₀+1
  obtain ⟨δ,hδ,hgap⟩ := hsep (Icc 0 C) isCompact_Icc
  let c := constantPotentialLimitDriftRate δ a 1 M W₀
  have hc : 0 < c := constantPotentialLimitDriftRate_pos hδ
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
  let B := constantIncrementField Q hQ
  let hB := constantIncrementField_bounded Q hQ
  let hBs := constantIncrementField_symmetric Q hQ
  have hPSD := constantTensor_realElliptic_zero Q hQ
  let D := closure (boundedPotentialAffineResolventCurves B hB k₀ K a 1 M W₀) ×ˢ
    closure (boundedPotentialAffineResolventCurves B hB k K a 1 M W₀)
  have hsub (q : Phase) :=
    closure_mono (boundedPotentialAffineResolventCurves_subset B hB hPSD q hK a 1 M W₀)
  have hcompact (q : Phase) : IsCompact (closure (boundedPotentialAffineResolventCurves B hB q K a 1 M W₀)) :=
    (isCompact_closure_symmetricPotentialAffineResolventCurves B hB hBs q hKcompact ha zero_lt_one).of_isClosed_subset
      isClosed_closure (hsub q)
  have hD : IsCompact D := (hcompact k₀).prod (hcompact k)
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
    real_properties_potentialAffineResolventCurves_closure B hB hBs k₀ ha zero_lt_one
      (hsub k₀ x.property.1) (interior_subset (hJK s hs))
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
    have h := constant_limit_potential_nonpersistence_of_finite_corridor Q hQ k₀ k hK ha zero_lt_one hM
      x.property.1 x.property.2 hbox hδ hgap hpos (hlog p.1 hp.1) hE₀ hEC hLen
    simpa only [Complex.ofReal_add,Complex.ofReal_one,μ,shiftedResolventLabel,T,U] using h
  obtain ⟨N,hN⟩ := uniform_common_eigenvalue_projection_encard_le_of_holomorphic_curves
    T U isOpen_interior hcT hcU
    (fun x => differentiableOn_potentialAffineResolventCurves_closure B hB hBs k₀ ha zero_lt_one (hsub k₀ x.property.1))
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
      ∃ x : D, ∀ s ∈ J, T x s = complexAffineResolventWithPotential A B hA hB W k₀ s ∧
        U x s = complexAffineResolventWithPotential A B hA hB W k s := by
    have hEll' (z : ℂ) (hz : z ∈ K) : RealElliptic (affineField A B z.re) a :=
      affineField_elliptic_of_nonneg_psd A B hEll hPSD (hK z hz)
    obtain ⟨f,_,hf⟩ := exists_mem_symmetricPotentialAffineResolventCurves A B hA hB hAs hBs W hWs
      k₀ hKcompact ha zero_lt_one hW hEll'
    obtain ⟨g,_,hg⟩ := exists_mem_symmetricPotentialAffineResolventCurves A B hA hB hAs hBs W hWs
      k hKcompact ha zero_lt_one hW hEll'
    have hfD : f ∈ boundedPotentialAffineResolventCurves B hB k₀ K a 1 M W₀ :=
      ⟨A,hA,W,hAs,hEll,hBound,hWs,hW,hW₀,hf⟩
    have hgD : g ∈ boundedPotentialAffineResolventCurves B hB k K a 1 M W₀ :=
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
      affineField_elliptic_of_nonneg_psd A B hEll hPSD (hs₀.trans_le hs.1).le
    have hne : ((E+1 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (show E+1 ≠ 0 by linarith)
    have hh' := (presentWithPotential_iff_complexAffineResolvent_eigenvalue A B hA hB hBs W k' s
      (E+1) ha zero_lt_one hell hW hne).mp hp
    simpa only [Complex.ofReal_add,Complex.ofReal_one,shiftedResolventLabel] using hh'
  refine ⟨⟨N,?_,?_⟩,?_⟩
  · intro A hA W hAs hEll hBound hWs hW hW₀
    obtain ⟨x,hx⟩ := hpair A hA W hAs hEll hBound hWs hW hW₀
    refine (encard_le_encard ?_).trans (hcount x)
    rintro s ⟨hs,E,hE,h₀,h₁⟩
    have hE₀ : -1 < E := by linarith only [hE.1]
    refine ⟨E,⟨hs,hE⟩,?_⟩
    rw [(hx s hs).1,(hx s hs).2]
    exact ⟨hEval A hA W hEll hW k₀ s hs E hE₀ h₀,hEval A hA W hEll hW k s hs E hE₀ h₁⟩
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
      (fun hk e he hp => hk e (he.trans_le (min_le_left _ _)) (hEval A hA W hEll hW k₀ s hsJ e (he' e he) hp))
      (fun hl e he hp => hl e (he.trans_le (min_le_left _ _)) (hEval A hA W hEll hW k s hsJ e (he' e he) hp))
  · obtain ⟨C',γ,δ',hC',hγ,hδ',hbound⟩ := uniform_shiftedResolventNearEnergy_volume_le T U isOpen_interior J I
      isCompact_Icc isCompact_Icc hJK (fun _ h => h.1) hcT hcU
      (fun x => differentiableOn_potentialAffineResolventCurves_closure B hB hBs k₀ ha zero_lt_one (hsub k₀ x.property.1))
      (fun x => differentiableOn_potentialAffineResolventCurves_closure B hB hBs k ha zero_lt_one (hsub k x.property.2))
      (fun x s hs => ⟨(hPropsT x s hs).1,(hPropsU x s hs).1,(hPropsT x s hs).2.1,(hPropsU x s hs).2.1⟩)
      (fun x s hs E hE => hnon x (s,E) ⟨hs,hE⟩)
    let d := min δ' (1/2)
    refine ⟨C',γ,d,hC',hγ,lt_min hδ' (by norm_num),?_⟩
    intro A hA W hAs hEll hBound hWs hW hW₀ ε hε
    obtain ⟨x,hx⟩ := hpair A hA W hAs hEll hBound hWs hW hW₀
    refine (measure_mono ?_).trans (hbound x ε ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩)
    rintro s ⟨hs,hbad⟩
    unfold TwoPhaseShiftedPotentialWindowClearance at hbad
    push Not at hbad
    obtain ⟨E,hE,⟨⟨e₀,he₀,hp₀⟩,⟨e₁,he₁,hp₁⟩⟩⟩ := hbad
    have hnear (e : ℝ) (he : |e-E| < ε) : -1 < e := by
      linarith only [(abs_lt.mp he).1,hE.1,hε.2,show d ≤ 1/2 from min_le_right _ _]
    have hν₀ := hEval A hA W hEll hW k₀ s hs e₀ (hnear e₀ he₀) hp₀
    have hν₁ := hEval A hA W hEll hW k s hs e₁ (hnear e₁ he₁) hp₁
    rw [← (hx s hs).1] at hν₀
    rw [← (hx s hs).2] at hν₁
    have hnorm₀ : ‖T x (s : ℂ)‖ ≤ 1 := by simpa only [inv_one] using (hPropsT x s hs).2.2.1
    have hnorm₁ : ‖U x (s : ℂ)‖ ≤ 1 := by simpa only [inv_one] using (hPropsU x s hs).2.2.1
    exact ⟨hs,E,hE,e₀,shifted_energy_nonneg_of_resolvent_norm hnorm₀ (hnear e₀ he₀) hν₀,
      e₁,shifted_energy_nonneg_of_resolvent_norm hnorm₁ (hnear e₁ he₁) hν₁,he₀.le,he₁.le,hν₀,hν₁⟩

/-- A rational kernel selects the comparison phase before the material and window bounds. -/
theorem uniform_rationalKernel_potential_count_clearance_and_nearCollision_below
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.PosSemidef) (hQ₀ : Q ≠ 0)
    (hker : HasRationalKernel Q) (k₀ : Phase) (O : Set Phase) (hO : IsOpen O) (hO₀ : O.Nonempty) :
    ∃ k ∈ O, ∀ {a M W₀ s₀ s₁ H : ℝ}, 0 < a → 0 ≤ M → 0 < s₀ → 0 ≤ H →
    (∃ N : ℕ, (∀ (A : Field) (_hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
      (∀ x i l, A x i l = A x l i) → RealElliptic A a →
      (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) →
      IsSelfAdjoint W → ComplexCoercive W 1 → ‖W‖ ≤ W₀ →
      {s ∈ Icc s₀ s₁ | ∃ E ∈ Icc 0 H, PresentWithPotential (affineField A (constantIncrementField Q hQ) s) W k₀ (E+1) ∧
        PresentWithPotential (affineField A (constantIncrementField Q hQ) s) W k (E+1)}.encard ≤ N) ∧
      ∀ F : Finset ℝ, (↑F : Set ℝ) ⊆ Icc s₀ s₁ → N < F.card →
        ∃ r > 0, ∀ (A : Field) (_hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
          (∀ x i l, A x i l = A x l i) → RealElliptic A a →
          (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) →
          IsSelfAdjoint W → ComplexCoercive W 1 → ‖W‖ ≤ W₀ →
          ∃ s ∈ F, TwoPhaseShiftedPotentialWindowClearance (affineField A (constantIncrementField Q hQ) s) W
            k₀ k (Icc 0 H) r) ∧
    ∃ C γ δ : ℝ, 0 < C ∧ 0 < γ ∧ 0 < δ ∧
      ∀ (A : Field) (_hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
        (∀ x i l, A x i l = A x l i) → RealElliptic A a →
        (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) →
        IsSelfAdjoint W → ComplexCoercive W 1 → ‖W‖ ≤ W₀ →
        ∀ ε ∈ Ioo 0 δ,
          volume {s ∈ Icc s₀ s₁ | ¬ TwoPhaseShiftedPotentialWindowClearance
            (affineField A (constantIncrementField Q hQ) s) W k₀ k (Icc 0 H) ε} ≤
            ENNReal.ofReal (C*ε^γ) := by
  obtain ⟨k,hk,hsep⟩ := rationalKernel_compact_gaps Q hQ hQ₀ hker k₀ O hO hO₀
  exact ⟨k,hk,fun {a M W₀ s₀ s₁ H} ha hM hs₀ hH =>
    uniform_constant_potential_count_clearance_and_nearCollision_below_of_gap Q hQ k₀ k hsep
      (W₀ := W₀) (s₁ := s₁) ha hM hs₀ hH⟩

/-- The uniform count and finite-list clearance, with their original interface. -/
theorem uniform_rationalKernel_potential_count_and_clearance_below
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.PosSemidef) (hQ₀ : Q ≠ 0)
    (hker : HasRationalKernel Q) (k₀ : Phase) (O : Set Phase) (hO : IsOpen O) (hO₀ : O.Nonempty) :
    ∃ k ∈ O, ∀ {a M W₀ s₀ s₁ H : ℝ}, 0 < a → 0 ≤ M → 0 < s₀ → 0 ≤ H →
    ∃ N : ℕ, (∀ (A : Field) (_hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
      (∀ x i l, A x i l = A x l i) → RealElliptic A a →
      (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) →
      IsSelfAdjoint W → ComplexCoercive W 1 → ‖W‖ ≤ W₀ →
      {s ∈ Icc s₀ s₁ | ∃ E ∈ Icc 0 H, PresentWithPotential (affineField A (constantIncrementField Q hQ) s) W k₀ (E+1) ∧
        PresentWithPotential (affineField A (constantIncrementField Q hQ) s) W k (E+1)}.encard ≤ N) ∧
      ∀ F : Finset ℝ, (↑F : Set ℝ) ⊆ Icc s₀ s₁ → N < F.card →
        ∃ r > 0, ∀ (A : Field) (_hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
          (∀ x i l, A x i l = A x l i) → RealElliptic A a →
          (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) →
          IsSelfAdjoint W → ComplexCoercive W 1 → ‖W‖ ≤ W₀ →
          ∃ s ∈ F, TwoPhaseShiftedPotentialWindowClearance (affineField A (constantIncrementField Q hQ) s) W
            k₀ k (Icc 0 H) r := by
  obtain ⟨k,hk,hpair⟩ := uniform_rationalKernel_potential_count_clearance_and_nearCollision_below Q hQ hQ₀ hker k₀ O hO hO₀
  exact ⟨k,hk,fun {a M W₀ s₀ s₁ H} ha hM hs₀ hH => (hpair (s₁ := s₁) (W₀ := W₀) ha hM hs₀ hH).1⟩

end PeriodicAcoustic
