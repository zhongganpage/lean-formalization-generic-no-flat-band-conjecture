import PeriodicAcoustic.PhysicalAxialPotentialLimitDrift
import PeriodicAcoustic.PhysicalAxialNonpersistence

/-! On a finite logarithmic corridor, the potential-dependent spectral
drift rules out persistence of limiting common resolvent eigenvalues. -/

noncomputable section

open Set Filter Module
open scoped Topology InnerProductSpace BoundedContinuousFunction

namespace PeriodicAcoustic

private def potentialLogCollisionWindow {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T U : ℝ → H →L[ℂ] H) (b L R C : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ (Icc L R ×ˢ Icc 0 C) ∩ {p | b*Real.exp (-p.1) ≤ p.2} |
    End.HasEigenvalue (T p.1).toLinearMap (axialLogSpectralLabel p) ∧
      End.HasEigenvalue (U p.1).toLinearMap (axialLogSpectralLabel p)}

private theorem normalizedLower_and_label_of_positive_resolvent
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} {b : ℝ} (hb : 0 < b)
    (hTs : IsSelfAdjoint T) (hnorm : ‖T‖ ≤ b⁻¹) (hpos : ∀ u : H, 0 ≤ (inner ℂ u (T u)).re)
    (t : ℝ) {ν : ℂ} (hν : ν ≠ 0) (he : End.HasEigenvalue T.toLinearMap ν) :
    b*Real.exp (-t) ≤ normalizedResolventEnergy t ν ∧
      axialLogSpectralLabel (t,normalizedResolventEnergy t ν) = ν := by
  have hreal : (ν.re : ℂ) = ν :=
    Complex.conj_eq_iff_re.mp (hTs.isSymmetric.conj_eigenvalue_eq_self he)
  obtain ⟨u,hu,hu₀⟩ := he.exists_hasEigenvector
  have he' : T u = ν • u := End.mem_eigenspace_iff.mp hu
  have huP : 0 < ‖u‖ := norm_pos_iff.mpr hu₀
  have huNorm : (inner ℂ u u).re = ‖u‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) u).symm
  have h := hpos u
  rw [he',inner_smul_right,← hreal,Complex.re_ofReal_mul,huNorm] at h
  have hν₀ := (mul_nonneg_iff_of_pos_right (sq_pos_of_pos huP)).mp h
  have hνne : ν.re ≠ 0 := fun h => hν (by simpa [h] using hreal.symm)
  have hνpos : 0 < ν.re := lt_of_le_of_ne hν₀ hνne.symm
  have hbnd : ‖ν‖ ≤ b⁻¹ := by
    apply (mul_le_mul_iff_left₀ huP).mp
    calc
      _ = ‖T u‖ := by rw [he',norm_smul]
      _ ≤ ‖T‖ * ‖u‖ := T.le_opNorm u
      _ ≤ b⁻¹ * ‖u‖ := mul_le_mul_of_nonneg_right hnorm huP.le
  have hre : b*ν.re ≤ 1 :=
    (mul_le_mul_of_nonneg_left ((Complex.re_le_norm ν).trans hbnd) hb.le).trans_eq
      (mul_inv_cancel₀ hb.ne')
  refine ⟨?_,axialLogSpectralLabel_normalizedResolventEnergy t hνpos hreal⟩
  rw [normalizedResolventEnergy,le_div_iff₀ hνpos]
  calc
    _ = Real.exp (-t) * (b*ν.re) := by ring
    _ ≤ Real.exp (-t)*1 := mul_le_mul_of_nonneg_left hre (Real.exp_pos _).le
    _ = _ := mul_one _

private theorem eventually_zero_of_log_condensation {S : Set (ℝ × ℝ)} {t e : ℝ}
    (hp : (t,e) ∈ collisionCondensation S) {D : ℝ → ℂ}
    (ha : AnalyticAt ℝ D t)
    (hcov : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,e), p ∈ S → D p.1 = 0) :
    ∀ᶠ u in 𝓝 t, D u = 0 := by
  apply ha.frequently_zero_iff_eventually_zero.mp
  intro hne
  have hn : ∀ᶠ u : ℝ in 𝓝 t, u ≠ t → D u ≠ 0 := eventually_nhdsWithin_iff.mp hne
  have hfst : Tendsto (Prod.fst : ℝ × ℝ → ℝ) (𝓝 (t,e)) (𝓝 t) := continuousAt_fst.tendsto
  obtain ⟨W,hW,hWo,hpW⟩ := eventually_nhds_iff.mp (hcov.and (hfst.eventually hn))
  apply hp W hWo hpW
  apply (Set.countable_singleton t).mono
  rintro _ ⟨p,⟨hp₀,hp₁⟩,rfl⟩
  by_contra h
  exact (hW p hp₀).2 h ((hW p hp₀).1 hp₁)

/-- The finite-corridor argument for analytic compact positive resolvents
with a prescribed reciprocal norm bound and uniform rightward drift on the
normalized energy window. -/
theorem log_resolvent_nonpersistence_of_bounded_finite_drift
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T U : ℝ → H →L[ℂ] H) {b c L R C t E : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hT : ∀ s ∈ Icc L R, AnalyticAt ℝ T s ∧ IsCompactOperator (T s) ∧ IsSelfAdjoint (T s) ∧
      ‖T s‖ ≤ b⁻¹ ∧ ∀ u, 0 ≤ (inner ℂ u (T s u)).re)
    (hU : ∀ s ∈ Icc L R, AnalyticAt ℝ U s ∧ IsCompactOperator (U s) ∧ IsSelfAdjoint (U s) ∧
      ‖U s‖ ≤ b⁻¹ ∧ ∀ u, 0 ≤ (inner ℂ u (U s u)).re)
    (hdrift : ∀ s ∈ Icc L R, ∀ (ν₀ : ℂ), 0 < ν₀.re → normalizedResolventEnergy s ν₀ ≤ C →
      End.HasEigenvalue (T s).toLinearMap ν₀ → End.HasEigenvalue (U s).toLinearMap ν₀ →
      ∃ W ∈ 𝓝 ν₀, ∀ᶠ u : ℝ in 𝓝[>] s, ∀ ν ∈ W,
        End.HasEigenvalue (T u).toLinearMap ν → End.HasEigenvalue (U u).toLinearMap ν →
        normalizedResolventEnergy u ν ≤ normalizedResolventEnergy s ν₀-c*(u-s))
    (ht : t ∈ Ioo L R) (hE : b*Real.exp (-t) ≤ E) (hEC : E < C) (hLen : E < c*(R-t)) :
    ¬ (∀ W ∈ 𝓝 (axialLogSpectralLabel (t,E)), ∀ᶠ u in 𝓝 t, ∃ ν ∈ W, ν ≠ 0 ∧
      End.HasEigenvalue (T u).toLinearMap ν ∧ End.HasEigenvalue (U u).toLinearMap ν) := by
  let S := potentialLogCollisionWindow T U b L R C
  let P := (Icc L R ×ˢ Icc 0 C) ∩ {p : ℝ × ℝ | b*Real.exp (-p.1) ≤ p.2}
  have hL (p : ℝ × ℝ) (hp : p ∈ P) : 0 < p.2 := (mul_pos hb (Real.exp_pos _)).trans_le hp.2
  have hS : IsClosed S := by
    apply IsCompact.isClosed
    have hel : Continuous (fun p : ℝ × ℝ => b*Real.exp (-p.1)) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_neg.comp continuous_fst))
    have hP : IsCompact P :=
      (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le hel continuous_snd)
    apply isCompact_common_nonzero_eigenvalue_relation (P := P) hP
    · exact fun p hp => (((hT p.1 hp.1.1).1.continuousAt).comp continuousAt_fst).continuousWithinAt
    · exact fun p hp => (((hU p.1 hp.1.1).1.continuousAt).comp continuousAt_fst).continuousWithinAt
    · exact fun p hp => (continuousAt_axialLogSpectralLabel (hL p hp).ne').continuousWithinAt
    · exact fun p hp => ⟨Complex.ofReal_ne_zero.mpr (div_pos (Real.exp_pos _) (hL p hp)).ne',
        (hT p.1 hp.1.1).2.1,(hU p.1 hp.1.1).2.1⟩
  have hshared (s e : ℝ) (hp : (s,e) ∈ collisionCondensation S) :
      ∀ W ∈ 𝓝 (axialLogSpectralLabel (s,e)), ∀ᶠ u in 𝓝 s, ∃ ν ∈ W, ν ≠ 0 ∧
        End.HasEigenvalue (T u).toLinearMap ν ∧ End.HasEigenvalue (U u).toLinearMap ν := by
    have hm := collisionCondensation_subset hS hp
    let μ := axialLogSpectralLabel (s,e)
    have hμ : μ ≠ 0 := Complex.ofReal_ne_zero.mpr (div_pos (Real.exp_pos _) (hL (s,e) hm.1)).ne'
    obtain ⟨hta,hTc,hTs,_,_⟩ := hT s hm.1.1.1
    obtain ⟨hua,hUc,hUs,_,_⟩ := hU s hm.1.1.1
    obtain ⟨D,hD,hfor,hrev⟩ :=
      exists_holomorphic_operator_collision_resultant (T s) (U s) hμ hTc hUc hTs hUs
    let Q (u : ℝ) := (T u,U u)
    have hQ : AnalyticAt ℝ Q s := hta.prod hua
    have hDQ : AnalyticAt ℝ (D ∘ Q) s := (hD.restrictScalars (𝕜 := ℝ)).comp (f := Q) hQ
    let J (p : ℝ × ℝ) := (Q p.1,axialLogSpectralLabel p)
    have hQ' : ContinuousAt (Q ∘ (Prod.fst : ℝ × ℝ → ℝ)) (s,e) :=
      (show ContinuousAt Q ((Prod.fst : ℝ × ℝ → ℝ) (s,e)) from hQ.continuousAt).comp continuousAt_fst
    have hJ : ContinuousAt J (s,e) :=
      hQ'.prodMk (continuousAt_axialLogSpectralLabel (hL (s,e) hm.1).ne')
    have hcov : ∀ᶠ p : ℝ × ℝ in 𝓝 (s,e), p ∈ S → (D ∘ Q) p.1 = 0 := by
      filter_upwards [hJ.tendsto.eventually hfor] with p hnear hp
      exact hnear hp.2.1 hp.2.2
    have hzero := eventually_zero_of_log_condensation hp hDQ hcov
    intro W hW
    filter_upwards [hzero,hQ.continuousAt.tendsto.eventually (hrev W hW)] with u hu hv using hv hu
  have hnormed (s : ℝ) (hs : s ∈ Icc L R) (ν : ℂ) (hν : ν ≠ 0)
      (hf : End.HasEigenvalue (T s).toLinearMap ν) :
      b*Real.exp (-s) ≤ normalizedResolventEnergy s ν ∧
        axialLogSpectralLabel (s,normalizedResolventEnergy s ν) = ν := by
    obtain ⟨_,_,hsa,hn,hp⟩ := hT s hs
    exact normalizedLower_and_label_of_positive_resolvent hb hsa hn hp s hν hf
  have hdrop : ∀ s e, (s,e) ∈ collisionCondensation S → s ∈ Ico t R →
      ∀ᶠ u in 𝓝[>] s, ∃ e', (u,e') ∈ S ∧ e' ≤ e-c*(u-s) := by
    intro s e hp hs
    have hm := collisionCondensation_subset hS hp
    have hloc : s ∈ Ioo L R := ⟨ht.1.trans_le hs.1,hs.2⟩
    have he : 0 < e := hL (s,e) hm.1
    let ν₀ := axialLogSpectralLabel (s,e)
    have hν₀ : 0 < ν₀.re := div_pos (Real.exp_pos _) he
    have hnC : normalizedResolventEnergy s ν₀ ≤ C := by
      simpa only [ν₀, normalizedResolventEnergy_axialLogSpectralLabel s e he.ne'] using hm.1.1.2.2
    obtain ⟨W,hW,hw⟩ := hdrift s hm.1.1.1 ν₀ hν₀ hnC hm.2.1 hm.2.2
    have hnear := hshared s e hp W hW
    have hloc' : ∀ᶠ u : ℝ in 𝓝[>] s, u ∈ Ioo L R :=
      nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hloc : Ioo L R ∈ 𝓝 s)
    filter_upwards [hw,nhdsWithin_le_nhds hnear,hloc',self_mem_nhdsWithin] with u hu hν huI hsu
    obtain ⟨ν,hνW,hνne,hfν,hgν⟩ := hν
    let d := normalizedResolventEnergy u ν
    have hdu : d ≤ e-c*(u-s) := by
      simpa only [ν₀,normalizedResolventEnergy_axialLogSpectralLabel s e he.ne'] using hu ν hνW hfν hgν
    have ⟨hlo,hlbl⟩ := hnormed u (Ioo_subset_Icc_self huI) ν hνne hfν
    have hdc : d ≤ C := (hdu.trans (sub_le_self _ (mul_nonneg hc.le (sub_nonneg.mpr (show s ≤ u from hsu.le))))).trans
      hm.1.1.2.2
    refine ⟨d,⟨⟨⟨Ioo_subset_Icc_self huI,⟨(mul_pos hb (Real.exp_pos _)).le.trans hlo,hdc⟩⟩,hlo⟩,?_⟩,hdu⟩
    rw [show axialLogSpectralLabel (u,d) = ν from hlbl]
    exact ⟨hfν,hgν⟩
  have hn := not_mem_collisionCondensation_of_finite_drop hS (fun p hp => hp.1.1.2.1)
    hc ht.2.le hLen hdrop
  intro hp
  apply hn
  apply collisionCondensation_of_local_persistence
  intro V hV
  let μ := axialLogSpectralLabel (t,E)
  have hE₀ : 0 < E := (mul_pos hb (Real.exp_pos _)).trans_le hE
  have hμ₀ : 0 < μ.re := div_pos (Real.exp_pos _) hE₀
  have hcont : ContinuousAt (fun p : ℝ × ℂ => normalizedResolventEnergy p.1 p.2) (t,μ) := by
    have hn : ContinuousAt (fun p : ℝ × ℂ => Real.exp (-p.1)) (t,μ) := by fun_prop
    have hd : ContinuousAt (fun p : ℝ × ℂ => p.2.re) (t,μ) := by fun_prop
    exact hn.div hd hμ₀.ne'
  have hcenter : normalizedResolventEnergy t μ = E :=
    normalizedResolventEnergy_axialLogSpectralLabel _ _ hE₀.ne'
  have hnear : ∀ᶠ p : ℝ × ℂ in 𝓝 (t,μ), normalizedResolventEnergy p.1 p.2 ∈ V ∩ Iio C :=
    hcont.tendsto.eventually (hcenter.symm ▸ inter_mem hV (gt_mem_nhds hEC))
  obtain ⟨Q,hQ,W,hW,hQW⟩ := mem_nhds_prod_iff.mp hnear
  filter_upwards [show ∀ᶠ u in 𝓝 t, u ∈ Q from hQ,hp W hW,isOpen_Ioo.mem_nhds ht] with u hu hν huI
  obtain ⟨ν,hνW,hνne,hfν,hgν⟩ := hν
  let d := normalizedResolventEnergy u ν
  have hd : d ∈ V ∩ Iio C := hQW (show (u,ν) ∈ Q ×ˢ W from ⟨hu,hνW⟩)
  have ⟨hlo,hlbl⟩ := hnormed u (Ioo_subset_Icc_self huI) ν hνne hfν
  refine ⟨d,hd.1,⟨⟨⟨Ioo_subset_Icc_self huI,⟨(mul_pos hb (Real.exp_pos _)).le.trans hlo,hd.2.le⟩⟩,hlo⟩,?_⟩⟩
  rw [show axialLogSpectralLabel (u,d) = ν from hlbl]
  exact ⟨hfν,hgν⟩

/-- The finite-corridor argument when the uniform drift is available at every
normalized energy. -/
theorem log_resolvent_nonpersistence_of_finite_drift
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T U : ℝ → H →L[ℂ] H) {b c L R C t E : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hT : ∀ s ∈ Icc L R, AnalyticAt ℝ T s ∧ IsCompactOperator (T s) ∧ IsSelfAdjoint (T s) ∧
      ‖T s‖ ≤ b⁻¹ ∧ ∀ u, 0 ≤ (inner ℂ u (T s u)).re)
    (hU : ∀ s ∈ Icc L R, AnalyticAt ℝ U s ∧ IsCompactOperator (U s) ∧ IsSelfAdjoint (U s) ∧
      ‖U s‖ ≤ b⁻¹ ∧ ∀ u, 0 ≤ (inner ℂ u (U s u)).re)
    (hdrift : ∀ s ∈ Icc L R, ∀ (ν₀ : ℂ), 0 < ν₀.re →
      End.HasEigenvalue (T s).toLinearMap ν₀ → End.HasEigenvalue (U s).toLinearMap ν₀ →
      ∃ W ∈ 𝓝 ν₀, ∀ᶠ u : ℝ in 𝓝[>] s, ∀ ν ∈ W,
        End.HasEigenvalue (T u).toLinearMap ν → End.HasEigenvalue (U u).toLinearMap ν →
        normalizedResolventEnergy u ν ≤ normalizedResolventEnergy s ν₀-c*(u-s))
    (ht : t ∈ Ioo L R) (hE : b*Real.exp (-t) ≤ E) (hEC : E < C) (hLen : E < c*(R-t)) :
    ¬ (∀ W ∈ 𝓝 (axialLogSpectralLabel (t,E)), ∀ᶠ u in 𝓝 t, ∃ ν ∈ W, ν ≠ 0 ∧
      End.HasEigenvalue (T u).toLinearMap ν ∧ End.HasEigenvalue (U u).toLinearMap ν) :=
  log_resolvent_nonpersistence_of_bounded_finite_drift T U hb hc hT hU
    (fun s hs ν hν _ => hdrift s hs ν hν) ht hE hEC hLen

private theorem axialLogPotentialResolvent_properties
    (j : Fin 3) (k : Phase) {K : Set ℂ} (hK : ∀ z ∈ K, 0 ≤ z.re)
    {a b M W₀ : ℝ} (ha : 0 < a) (hb : 0 < b)
    {f : K →ᵇ (CellL2 →L[ℂ] CellL2)}
    (hf : f ∈ closure (boundedAxialPotentialResolventCurves j k K a b M W₀))
    {t : ℝ} (ht : (Real.exp t : ℂ) ∈ interior K) :
    AnalyticAt ℝ (axialLogResolvent f) t ∧ IsCompactOperator (axialLogResolvent f t) ∧
      IsSelfAdjoint (axialLogResolvent f t) ∧ ‖axialLogResolvent f t‖ ≤ b⁻¹ ∧
      ∀ u : CellL2, 0 ≤ (inner ℂ u (axialLogResolvent f t u)).re := by
  let B := axialStiffnessField j
  let hB := axialStiffnessField_bounded j
  have hfs := closure_mono (boundedAxialPotentialResolventCurves_subset j k hK a b M W₀) hf
  have hA := (differentiableOn_potentialAffineResolventCurves_closure B hB (axialStiffnessField_symmetric j)
    k ha hb hfs).analyticOnNhd isOpen_interior _ ht
  have hE : AnalyticAt ℝ (fun u : ℝ => (Real.exp u : ℂ)) t :=
    (Complex.ofRealCLM.analyticAt _).comp (f := Real.exp) analyticAt_rexp
  exact ⟨(hA.restrictScalars (𝕜 := ℝ)).comp (f := fun u : ℝ => (Real.exp u : ℂ)) hE,
    real_properties_potentialAffineResolventCurves_closure B hB (axialStiffnessField_symmetric j)
      k ha hb hfs (interior_subset ht)⟩

/-- A sufficiently long positive logarithmic corridor rules out
persistence of a common shifted potential energy. E is the shifted
energy in the original parameter s. -/
theorem axial_limit_potential_nonpersistence_of_finite_corridor
    (j : Fin 3) {K : Set ℂ} (hK : ∀ z ∈ K, 0 ≤ z.re) {a b M W₀ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hM : 0 ≤ M) {f g : K →ᵇ (CellL2 →L[ℂ] CellL2)}
    (hf : f ∈ closure (boundedAxialPotentialResolventCurves j 0 K a b M W₀))
    (hg : g ∈ closure (boundedAxialPotentialResolventCurves j (axialComparisonPhase j) K a b M W₀))
    {L R C s E : ℝ} (hbox : ∀ u ∈ Icc L R, (Real.exp u : ℂ) ∈ interior K)
    (hs : 0 < s) (ht : Real.log s ∈ Ioo L R) (hE : b ≤ E) (hEC : E/s < C)
    (hLength : E/s < axialPotentialLimitCommonDriftRate a b M W₀*(R-Real.log s)) :
    ¬ (∀ W ∈ 𝓝 ((E : ℂ)⁻¹), ∀ᶠ u : ℝ in 𝓝 s, ∃ ν ∈ W, ν ≠ 0 ∧
      End.HasEigenvalue (extendBoundedCurve f (u : ℂ)).toLinearMap ν ∧
      End.HasEigenvalue (extendBoundedCurve g (u : ℂ)).toLinearMap ν) := by
  have hlabel : axialLogSpectralLabel (Real.log s,E/s) = (E : ℂ)⁻¹ := by
    simp only [axialLogSpectralLabel,Real.exp_neg,Real.exp_log hs]
    push_cast
    have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have hEC' : (E : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hb.trans_le hE).ne'
    field_simp
  have hlogE : b*Real.exp (-Real.log s) ≤ E/s := by
    rw [Real.exp_neg,Real.exp_log hs,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hE hs.le
  intro hp
  apply log_resolvent_nonpersistence_of_finite_drift (axialLogResolvent f) (axialLogResolvent g)
    hb (axialPotentialLimitCommonDriftRate_pos a b M W₀)
    (fun u hu => axialLogPotentialResolvent_properties j 0 hK ha hb hf (hbox u hu))
    (fun u hu => axialLogPotentialResolvent_properties j _ hK ha hb hg (hbox u hu))
    (fun u hu ν₀ => axial_pair_limit_potentialResolvent_eventually_right_drop j hK ha hb hM hf hg
      (hbox u hu) (ν₀ := ν₀))
    ht hlogE hEC hLength
  intro W hW
  have hexp : Tendsto Real.exp (𝓝 (Real.log s)) (𝓝 s) := by
    simpa only [Real.exp_log hs] using (Real.continuous_exp.continuousAt (x := Real.log s)).tendsto
  exact hexp.eventually (hp W (hlabel ▸ hW))

end PeriodicAcoustic
