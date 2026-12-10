import PeriodicAcoustic.PhysicalAxialLimitDrift
import PeriodicAcoustic.CompactResolventCollisions
import PeriodicAcoustic.FiniteCollisionCorridor
import PeriodicAcoustic.HolomorphicCollisionResultant

/-! Uniform spectral drift rules out persistent common energies of
limiting physical axial resolvents on a finite logarithmic corridor. -/

noncomputable section

open Set Filter Module
open scoped Topology BoundedContinuousFunction

namespace PeriodicAcoustic

/-- Reference resolvent at the real adjustment exp t. -/
def axialLogResolvent {K : Set ℂ} (f : K →ᵇ (CellL2 →L[ℂ] CellL2)) (t : ℝ) :
    CellL2 →L[ℂ] CellL2 :=
  extendBoundedCurve f (Real.exp t : ℂ)

/-- Inverse of the normalized energy coordinate on positive energies. -/
def axialLogSpectralLabel (p : ℝ × ℝ) : ℂ :=
  ((Real.exp (-p.1)/p.2 : ℝ) : ℂ)

theorem normalizedResolventEnergy_axialLogSpectralLabel (t E : ℝ) (hE : E ≠ 0) :
    normalizedResolventEnergy t (axialLogSpectralLabel (t,E)) = E := by
  simp only [normalizedResolventEnergy,axialLogSpectralLabel,Complex.ofReal_re]
  field_simp [Real.exp_ne_zero (-t)]

theorem axialLogSpectralLabel_normalizedResolventEnergy (t : ℝ) {ν : ℂ}
    (hν : 0 < ν.re) (hreal : (ν.re : ℂ) = ν) :
    axialLogSpectralLabel (t,normalizedResolventEnergy t ν) = ν := by
  change ((Real.exp (-t)/(Real.exp (-t)/ν.re) : ℝ) : ℂ) = ν
  rw [← hreal]
  norm_cast
  field_simp [Real.exp_ne_zero (-t)]

theorem continuousAt_axialLogSpectralLabel {p : ℝ × ℝ} (hp : p.2 ≠ 0) :
    ContinuousAt axialLogSpectralLabel p := by
  have he : Continuous (fun q : ℝ × ℝ => Real.exp (-q.1)) :=
    Real.continuous_exp.comp (continuous_neg.comp continuous_fst)
  exact Complex.continuous_ofReal.continuousAt.comp (he.continuousAt.div continuousAt_snd hp)

theorem analyticAt_axialLogResolvent_of_boundedAxialClosure
    (j : Fin 3) (k : Phase) {K : Set ℂ} (hK : ∀ z ∈ K, 0 ≤ z.re)
    {a M : ℝ} (ha : 0 < a) {f : K →ᵇ (CellL2 →L[ℂ] CellL2)}
    (hf : f ∈ closure (boundedAxialResolventCurves j k K a M))
    {t : ℝ} (ht : (Real.exp t : ℂ) ∈ interior K) :
    AnalyticAt ℝ (axialLogResolvent f) t := by
  have hfs := closure_mono (boundedAxialResolventCurves_subset j k hK a M) hf
  have hA := (differentiableOn_symmetricAffineResolventCurves_closure _ _ (axialStiffnessField_symmetric j)
    k ha hfs).analyticOnNhd isOpen_interior _ ht
  have hE : AnalyticAt ℝ (fun u : ℝ => (Real.exp u : ℂ)) t :=
    (Complex.ofRealCLM.analyticAt _).comp (f := Real.exp) analyticAt_rexp
  exact (hA.restrictScalars (𝕜 := ℝ)).comp (f := fun u : ℝ => (Real.exp u : ℂ)) hE

private theorem real_properties_axialLogResolvent_of_closure
    (j : Fin 3) (k : Phase) {K : Set ℂ} (hK : ∀ z ∈ K, 0 ≤ z.re)
    {a M : ℝ} (ha : 0 < a) {f : K →ᵇ (CellL2 →L[ℂ] CellL2)}
    (hf : f ∈ closure (boundedAxialResolventCurves j k K a M))
    {t : ℝ} (ht : (Real.exp t : ℂ) ∈ K) :
    IsCompactOperator (axialLogResolvent f t) ∧ IsSelfAdjoint (axialLogResolvent f t) ∧
      ‖axialLogResolvent f t‖ ≤ 1 ∧
      ∀ u : CellL2, 0 ≤ (inner ℂ u (axialLogResolvent f t u)).re :=
  real_properties_extendBoundedCurve_of_symmetricAffineResolventCurves_closure _ _
    (axialStiffnessField_symmetric j) k ha
    (closure_mono (boundedAxialResolventCurves_subset j k hK a M) hf) ht

private theorem axialLogWindow_lower_and_label
    (j : Fin 3) (k : Phase) {K : Set ℂ} (hK : ∀ z ∈ K, 0 ≤ z.re)
    {a M : ℝ} (ha : 0 < a) {f : K →ᵇ (CellL2 →L[ℂ] CellL2)}
    (hf : f ∈ closure (boundedAxialResolventCurves j k K a M))
    {t : ℝ} (ht : (Real.exp t : ℂ) ∈ K) {ν : ℂ} (hν : ν ≠ 0)
    (he : End.HasEigenvalue (axialLogResolvent f t).toLinearMap ν) :
    Real.exp (-t) ≤ normalizedResolventEnergy t ν ∧
      axialLogSpectralLabel (t,normalizedResolventEnergy t ν) = ν := by
  obtain ⟨_,hs,hn,hp⟩ := real_properties_axialLogResolvent_of_closure j k hK ha hf ht
  obtain ⟨hreal,hpos,hνle⟩ := eigenvalue_real_pos_le_one_of_positive_contraction hs hn hp hν he
  refine ⟨?_,axialLogSpectralLabel_normalizedResolventEnergy t hpos hreal⟩
  rw [normalizedResolventEnergy,le_div_iff₀ hpos]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hνle (Real.exp_pos _).le

/-- The compact-window collision relation in logarithmic time and
normalized shifted energy. -/
def axialLimitLogCollisions {K : Set ℂ} (f g : K →ᵇ (CellL2 →L[ℂ] CellL2))
    (L U C : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ (Icc L U ×ˢ Icc 0 C) ∩ {p | Real.exp (-p.1) ≤ p.2} |
    End.HasEigenvalue (axialLogResolvent f p.1).toLinearMap (axialLogSpectralLabel p) ∧
    End.HasEigenvalue (axialLogResolvent g p.1).toLinearMap (axialLogSpectralLabel p)}

theorem isCompact_axialLimitLogCollisions
    (j : Fin 3) {K : Set ℂ} (hK : ∀ z ∈ K, 0 ≤ z.re) {a M : ℝ} (ha : 0 < a)
    {f g : K →ᵇ (CellL2 →L[ℂ] CellL2)}
    (hf : f ∈ closure (boundedAxialResolventCurves j 0 K a M))
    (hg : g ∈ closure (boundedAxialResolventCurves j (axialComparisonPhase j) K a M))
    {L U C : ℝ} (hbox : ∀ t ∈ Icc L U, (Real.exp t : ℂ) ∈ interior K) :
    IsCompact (axialLimitLogCollisions f g L U C) := by
  let P := (Icc L U ×ˢ Icc 0 C) ∩ {p : ℝ × ℝ | Real.exp (-p.1) ≤ p.2}
  have hel : Continuous (fun p : ℝ × ℝ => Real.exp (-p.1)) :=
    Real.continuous_exp.comp (continuous_neg.comp continuous_fst)
  have hP : IsCompact P := (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le hel continuous_snd)
  apply isCompact_common_nonzero_eigenvalue_relation (P := P) hP
  · exact fun p hp => ((analyticAt_axialLogResolvent_of_boundedAxialClosure j 0 hK ha hf
      (hbox p.1 hp.1.1)).continuousAt.comp continuousAt_fst).continuousWithinAt
  · exact fun p hp => ((analyticAt_axialLogResolvent_of_boundedAxialClosure j _ hK ha hg
      (hbox p.1 hp.1.1)).continuousAt.comp continuousAt_fst).continuousWithinAt
  · exact fun p hp => (continuousAt_axialLogSpectralLabel ((Real.exp_pos _).trans_le hp.2).ne').continuousWithinAt
  · intro p hp
    have hpos := (Real.exp_pos _).trans_le hp.2
    have ht := interior_subset (hbox p.1 hp.1.1)
    exact ⟨Complex.ofReal_ne_zero.mpr (div_pos (Real.exp_pos (-p.1)) hpos).ne',
      (real_properties_axialLogResolvent_of_closure j 0 hK ha hf ht).1,
      (real_properties_axialLogResolvent_of_closure j _ hK ha hg ht).1⟩

private theorem eventually_zero_of_condensation {S : Set (ℝ × ℝ)} {t e : ℝ}
    (hp : (t,e) ∈ collisionCondensation S) {D : ℝ → ℂ}
    (ha : AnalyticAt ℝ D t)
    (hcov : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,e), p ∈ S → D p.1 = 0) :
    ∀ᶠ u in 𝓝 t, D u = 0 := by
  apply ha.frequently_zero_iff_eventually_zero.mp
  intro hne
  have hn : ∀ᶠ u : ℝ in 𝓝 t, u ≠ t → D u ≠ 0 := eventually_nhdsWithin_iff.mp hne
  have hfst : Tendsto (Prod.fst : ℝ × ℝ → ℝ) (𝓝 (t,e)) (𝓝 t) := continuousAt_fst.tendsto
  have hne' : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,e), p.1 ≠ t → D p.1 ≠ 0 :=
    hfst.eventually hn
  obtain ⟨W,hW,hWo,hpW⟩ := eventually_nhds_iff.mp (hcov.and hne')
  apply hp W hWo hpW
  apply (Set.countable_singleton t).mono
  rintro _ ⟨p,⟨hp₀,hp₁⟩,rfl⟩
  by_contra h
  exact (hW p hp₀).2 h ((hW p hp₀).1 hp₁)

/-- Condensation of the collision window forces common eigenvalues
arbitrarily close to the central eigenvalue throughout a neighborhood.
The statement concerns the physical limit curves at fixed data. -/
theorem axialLimitLogCondensation_eventually_shared_eigenvalue
    (j : Fin 3) {K : Set ℂ} (hK : ∀ z ∈ K, 0 ≤ z.re) {a M : ℝ} (ha : 0 < a)
    {f g : K →ᵇ (CellL2 →L[ℂ] CellL2)}
    (hf : f ∈ closure (boundedAxialResolventCurves j 0 K a M))
    (hg : g ∈ closure (boundedAxialResolventCurves j (axialComparisonPhase j) K a M))
    {L U C : ℝ} (hbox : ∀ t ∈ Icc L U, (Real.exp t : ℂ) ∈ interior K)
    {t E : ℝ} (hp : (t,E) ∈ collisionCondensation (axialLimitLogCollisions f g L U C)) :
    ∀ W ∈ 𝓝 (axialLogSpectralLabel (t,E)), ∀ᶠ u in 𝓝 t, ∃ ν ∈ W, ν ≠ 0 ∧
      End.HasEigenvalue (axialLogResolvent f u).toLinearMap ν ∧
      End.HasEigenvalue (axialLogResolvent g u).toLinearMap ν := by
  let S := axialLimitLogCollisions f g L U C
  have hS : IsClosed S := (isCompact_axialLimitLogCollisions j hK ha hf hg hbox).isClosed
  have hmem := collisionCondensation_subset hS hp
  have ht := hbox t hmem.1.1.1
  have hE : 0 < E := (Real.exp_pos _).trans_le hmem.1.2
  let μ := axialLogSpectralLabel (t,E)
  have hμ : μ ≠ 0 := Complex.ofReal_ne_zero.mpr (div_pos (Real.exp_pos (-t)) hE).ne'
  obtain ⟨hkf,hsf,_,_⟩ := real_properties_axialLogResolvent_of_closure j 0 hK ha hf (interior_subset ht)
  obtain ⟨hkg,hsg,_,_⟩ := real_properties_axialLogResolvent_of_closure j _ hK ha hg (interior_subset ht)
  obtain ⟨D,hD,hfor,hrev⟩ :=
    exists_holomorphic_operator_collision_resultant _ _ hμ hkf hkg hsf hsg
  let Q (u : ℝ) := (axialLogResolvent f u,axialLogResolvent g u)
  have hQ : AnalyticAt ℝ Q t :=
    (analyticAt_axialLogResolvent_of_boundedAxialClosure j 0 hK ha hf ht).prod
      (analyticAt_axialLogResolvent_of_boundedAxialClosure j _ hK ha hg ht)
  have hDQ : AnalyticAt ℝ (D ∘ Q) t := (hD.restrictScalars (𝕜 := ℝ)).comp (f := Q) hQ
  let J (p : ℝ × ℝ) := (Q p.1,axialLogSpectralLabel p)
  have hQ' : ContinuousAt (Q ∘ (Prod.fst : ℝ × ℝ → ℝ)) (t,E) :=
    (show ContinuousAt Q ((Prod.fst : ℝ × ℝ → ℝ) (t,E)) from hQ.continuousAt).comp continuousAt_fst
  have hJ : ContinuousAt J (t,E) :=
    hQ'.prodMk (continuousAt_axialLogSpectralLabel hE.ne')
  have hcov : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,E), p ∈ S → (D ∘ Q) p.1 = 0 := by
    filter_upwards [hJ.tendsto.eventually hfor] with p hnear hp
    exact hnear hp.2.1 hp.2.2
  have hzero := eventually_zero_of_condensation hp hDQ hcov
  intro W hW
  filter_upwards [hzero,hQ.continuousAt.tendsto.eventually (hrev W hW)] with u hu hv using hv hu

/-- An initial common eigenvalue within the normalized energy cap
cannot persist through a neighborhood if the forward logarithmic
corridor is long enough for the uniform drift to cross zero. -/
theorem axial_limit_log_nonpersistence_of_finite_corridor
    (j : Fin 3) {K : Set ℂ} (hK : ∀ z ∈ K, 0 ≤ z.re) {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    {f g : K →ᵇ (CellL2 →L[ℂ] CellL2)}
    (hf : f ∈ closure (boundedAxialResolventCurves j 0 K a M))
    (hg : g ∈ closure (boundedAxialResolventCurves j (axialComparisonPhase j) K a M))
    {L U C t E : ℝ} (hbox : ∀ u ∈ Icc L U, (Real.exp u : ℂ) ∈ interior K)
    (ht : t ∈ Ioo L U) (hE : Real.exp (-t) ≤ E) (hEC : E < C)
    (hLength : E < axialLimitCommonDriftRate a M*(U-t)) :
    ¬ (∀ W ∈ 𝓝 (axialLogSpectralLabel (t,E)), ∀ᶠ u in 𝓝 t, ∃ ν ∈ W, ν ≠ 0 ∧
      End.HasEigenvalue (axialLogResolvent f u).toLinearMap ν ∧
      End.HasEigenvalue (axialLogResolvent g u).toLinearMap ν) := by
  let S := axialLimitLogCollisions f g L U C
  let c := axialLimitCommonDriftRate a M
  let μ := axialLogSpectralLabel (t,E)
  have hS : IsClosed S := (isCompact_axialLimitLogCollisions j hK ha hf hg hbox).isClosed
  have hpos (p) (hp : p ∈ S) : 0 ≤ p.2 := hp.1.1.2.1
  have hc : 0 < c := axialLimitCommonDriftRate_pos a M
  have hdrop : ∀ s e, (s,e) ∈ collisionCondensation S → s ∈ Ico t U →
      ∀ᶠ u in 𝓝[>] s, ∃ e', (u,e') ∈ S ∧ e' ≤ e-c*(u-s) := by
    intro s e hp hs
    have hmem := collisionCondensation_subset hS hp
    have hloc : s ∈ Ioo L U := ⟨ht.1.trans_le hs.1,hs.2⟩
    have hsk := hbox s (Ioo_subset_Icc_self hloc)
    have he : 0 < e := (Real.exp_pos _).trans_le hmem.1.2
    let ν₀ := axialLogSpectralLabel (s,e)
    have hν₀ : 0 < ν₀.re := div_pos (Real.exp_pos _) he
    obtain ⟨W,hW,hw⟩ := axial_pair_limit_resolvent_eventually_right_drop j hK ha hM hf hg
      hsk hν₀ hmem.2.1 hmem.2.2
    have hnear := axialLimitLogCondensation_eventually_shared_eigenvalue j hK ha hf hg hbox hp W hW
    have hloc' : ∀ᶠ u : ℝ in 𝓝[>] s, u ∈ Ioo L U :=
      nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hloc : Ioo L U ∈ 𝓝 s)
    filter_upwards [hw,nhdsWithin_le_nhds hnear,hloc',self_mem_nhdsWithin] with u hu hν huI hsu
    obtain ⟨ν,hνW,hνne,hfν,hgν⟩ := hν
    let d := normalizedResolventEnergy u ν
    have hdu : d ≤ e-c*(u-s) := by
      simpa only [ν₀,c,normalizedResolventEnergy_axialLogSpectralLabel s e he.ne'] using
        hu ν hνW hfν hgν
    have hud := (hbox u (Ioo_subset_Icc_self huI))
    have ⟨hlo,hlbl⟩ := axialLogWindow_lower_and_label j 0 hK ha hf (interior_subset hud) hνne hfν
    have hdc : d ≤ C := (hdu.trans (sub_le_self _ (mul_nonneg hc.le (sub_nonneg.mpr (show s ≤ u from hsu.le))))).trans
      hmem.1.1.2.2
    refine ⟨d,⟨⟨⟨Ioo_subset_Icc_self huI, ⟨(Real.exp_pos _).le.trans hlo,hdc⟩⟩,hlo⟩,?_⟩,hdu⟩
    rw [show axialLogSpectralLabel (u,d) = ν from hlbl]
    exact ⟨hfν,hgν⟩
  have hn := not_mem_collisionCondensation_of_finite_drop hS hpos hc ht.2.le hLength hdrop
  intro hp
  apply hn
  apply collisionCondensation_of_local_persistence
  intro V hV
  have hEpos : 0 < E := (Real.exp_pos _).trans_le hE
  have hμpos : 0 < μ.re := div_pos (Real.exp_pos _) hEpos
  have hcont : ContinuousAt (fun p : ℝ × ℂ => normalizedResolventEnergy p.1 p.2) (t,μ) := by
    have hn : ContinuousAt (fun p : ℝ × ℂ => Real.exp (-p.1)) (t,μ) := by fun_prop
    have hd : ContinuousAt (fun p : ℝ × ℂ => p.2.re) (t,μ) := by fun_prop
    exact hn.div hd hμpos.ne'
  have hcenter : normalizedResolventEnergy t μ = E :=
    normalizedResolventEnergy_axialLogSpectralLabel _ _ hEpos.ne'
  have hnear : ∀ᶠ p : ℝ × ℂ in 𝓝 (t,μ), normalizedResolventEnergy p.1 p.2 ∈ V ∩ Iio C :=
    hcont.tendsto.eventually (hcenter.symm ▸ inter_mem hV (gt_mem_nhds hEC))
  obtain ⟨Q,hQ,W,hW,hQW⟩ := mem_nhds_prod_iff.mp hnear
  filter_upwards [show ∀ᶠ u in 𝓝 t, u ∈ Q from hQ, hp W hW,isOpen_Ioo.mem_nhds ht] with u hu hν huI
  obtain ⟨ν,hνW,hνne,hfν,hgν⟩ := hν
  let d := normalizedResolventEnergy u ν
  have hd : d ∈ V ∩ Iio C := hQW (show (u,ν) ∈ Q ×ˢ W from ⟨hu,hνW⟩)
  have hud := hbox u (Ioo_subset_Icc_self huI)
  have ⟨hlo,hlbl⟩ := axialLogWindow_lower_and_label j 0 hK ha hf (interior_subset hud) hνne hfν
  refine ⟨d,hd.1,⟨⟨⟨Ioo_subset_Icc_self huI,⟨(Real.exp_pos _).le.trans hlo,hd.2.le⟩⟩,hlo⟩,?_⟩⟩
  rw [show axialLogSpectralLabel (u,d) = ν from hlbl]
  exact ⟨hfν,hgν⟩

/-- The finite-corridor nonpersistence theorem in the original positive
adjustment parameter and unshifted energy. Its conclusion matches the
local nonpersistence hypothesis of uniform holomorphic collision counting. -/
theorem axial_limit_nonpersistence_of_finite_corridor
    (j : Fin 3) {K : Set ℂ} (hK : ∀ z ∈ K, 0 ≤ z.re) {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    {f g : K →ᵇ (CellL2 →L[ℂ] CellL2)}
    (hf : f ∈ closure (boundedAxialResolventCurves j 0 K a M))
    (hg : g ∈ closure (boundedAxialResolventCurves j (axialComparisonPhase j) K a M))
    {L U C s E : ℝ} (hbox : ∀ u ∈ Icc L U, (Real.exp u : ℂ) ∈ interior K)
    (hs : 0 < s) (ht : Real.log s ∈ Ioo L U) (hE : 0 ≤ E) (hEC : (E+1)/s < C)
    (hLength : (E+1)/s < axialLimitCommonDriftRate a M*(U-Real.log s)) :
    ¬ (∀ W ∈ 𝓝 (((E : ℂ)+1)⁻¹), ∀ᶠ u : ℝ in 𝓝 s, ∃ ν ∈ W, ν ≠ 0 ∧
      End.HasEigenvalue (extendBoundedCurve f (u : ℂ)).toLinearMap ν ∧
      End.HasEigenvalue (extendBoundedCurve g (u : ℂ)).toLinearMap ν) := by
  have hlogE : Real.exp (-Real.log s) ≤ (E+1)/s := by
    rw [Real.exp_neg,Real.exp_log hs,← one_div]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left hE) hs.le
  have hlabel : axialLogSpectralLabel (Real.log s,(E+1)/s) = ((E : ℂ)+1)⁻¹ := by
    simp only [axialLogSpectralLabel,Real.exp_neg,Real.exp_log hs]
    push_cast
    have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have hEC' : (E : ℂ)+1 ≠ 0 := by
      exact_mod_cast (show E+1 ≠ 0 from (add_pos_of_nonneg_of_pos hE zero_lt_one).ne')
    field_simp
  intro hp
  apply axial_limit_log_nonpersistence_of_finite_corridor j hK ha hM hf hg hbox ht hlogE hEC hLength
  intro W hW
  have hexp : Tendsto Real.exp (𝓝 (Real.log s)) (𝓝 s) := by
    simpa only [Real.exp_log hs] using (Real.continuous_exp.continuousAt (x := Real.log s)).tendsto
  exact hexp.eventually (hp W (hlabel ▸ hW))

end PeriodicAcoustic
