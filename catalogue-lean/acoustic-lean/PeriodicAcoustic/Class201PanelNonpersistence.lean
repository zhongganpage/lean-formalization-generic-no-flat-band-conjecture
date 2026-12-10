import PeriodicAcoustic.Class201PanelClearance
import PeriodicAcoustic.Class201PanelCollision
import PeriodicAcoustic.PhysicalAxialPotentialNonpersistence

/-! Finite-corridor nonpersistence for a panel whose separating
phase may change with the normalized energy. -/

noncomputable section

open Set Filter Module
open scoped Topology InnerProductSpace BoundedContinuousFunction ComplexConjugate

namespace PeriodicAcoustic

open private normalizedLower_and_label_of_positive_resolvent eventually_zero_of_log_condensation
  from PeriodicAcoustic.PhysicalAxialPotentialNonpersistence

/-- At any common nonzero eigenvalue a positive rightward normalized
energy drop at one panel phase suffices. A finite logarithmic corridor
then precludes persistence of the full-panel collision. -/
theorem class201_log_panel_nonpersistence_of_bounded_finite_drift
    {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : ι → ℝ → H →L[ℂ] H) (j₀ : ι) {b c L R C t E : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hT : ∀ j s, s ∈ Icc L R → AnalyticAt ℝ (T j) s ∧ IsCompactOperator (T j s) ∧
      IsSelfAdjoint (T j s) ∧ ‖T j s‖ ≤ b⁻¹ ∧ ∀ u, 0 ≤ (inner ℂ u (T j s u)).re)
    (hdrift : ∀ s ∈ Icc L R, ∀ (ν₀ : ℂ), 0 < ν₀.re → normalizedResolventEnergy s ν₀ ≤ C →
      (∀ j, End.HasEigenvalue (T j s).toLinearMap ν₀) →
      ∃ W ∈ 𝓝 ν₀, ∀ᶠ u : ℝ in 𝓝[>] s, ∀ ν ∈ W,
        (∀ j, End.HasEigenvalue (T j u).toLinearMap ν) →
        normalizedResolventEnergy u ν ≤ normalizedResolventEnergy s ν₀-c*(u-s))
    (ht : t ∈ Ioo L R) (hE : b*Real.exp (-t) ≤ E) (hEC : E < C) (hLen : E < c*(R-t)) :
    ¬ (∀ W ∈ 𝓝 (axialLogSpectralLabel (t,E)), ∀ᶠ u in 𝓝 t, ∃ ν ∈ W, ν ≠ 0 ∧
      ∀ j, End.HasEigenvalue (T j u).toLinearMap ν) := by
  let P := (Icc L R ×ˢ Icc 0 C) ∩ {p : ℝ × ℝ | b*Real.exp (-p.1) ≤ p.2}
  let S := {p ∈ P | ∀ j, End.HasEigenvalue (T j p.1).toLinearMap (axialLogSpectralLabel p)}
  have hL (p : ℝ × ℝ) (hp : p ∈ P) : 0 < p.2 := (mul_pos hb (Real.exp_pos _)).trans_le hp.2
  have hS : IsClosed S := by
    apply IsCompact.isClosed
    have hel : Continuous (fun p : ℝ × ℝ => b*Real.exp (-p.1)) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_neg.comp continuous_fst))
    have hP : IsCompact P :=
      (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le hel continuous_snd)
    apply isCompact_panel_nonzero_eigenvalue_relation hP (fun j p => T j p.1)
    · exact fun j p hp => (((hT j p.1 hp.1.1).1.continuousAt).comp continuousAt_fst).continuousWithinAt
    · exact fun p hp => (continuousAt_axialLogSpectralLabel (hL p hp).ne').continuousWithinAt
    · exact fun p hp => ⟨Complex.ofReal_ne_zero.mpr (div_pos (Real.exp_pos _) (hL p hp)).ne',
        fun j => (hT j p.1 hp.1.1).2.1⟩
  have hshared (s e : ℝ) (hp : (s,e) ∈ collisionCondensation S) (hs : s ∈ Ioo L R) :
      ∀ W ∈ 𝓝 (axialLogSpectralLabel (s,e)), ∀ᶠ u in 𝓝 s, ∃ ν ∈ W, ν ≠ 0 ∧
        ∀ j, End.HasEigenvalue (T j u).toLinearMap ν := by
    have hm := collisionCondensation_subset hS hp
    let μ := axialLogSpectralLabel (s,e)
    have hμ : μ ≠ 0 := Complex.ofReal_ne_zero.mpr (div_pos (Real.exp_pos _) (hL (s,e) hm.1)).ne'
    let Q (u : ℝ) (j : ι) := T j u
    obtain ⟨D,hD,hfor,hrev⟩ := exists_analytic_panel_operator_resultant (Q s) j₀ μ hμ
      (fun j => (hT j s hm.1.1.1).2.1) (fun j => (hT j s hm.1.1.1).2.2.1)
    have hQ : AnalyticAt ℝ Q s := AnalyticAt.pi fun j => (hT j s hm.1.1.1).1
    have hDQ : AnalyticAt ℝ (D ∘ Q) s := hD.comp (f := Q) hQ
    let J (p : ℝ × ℝ) := (Q p.1,axialLogSpectralLabel p)
    have hQ' : ContinuousAt (Q ∘ (Prod.fst : ℝ × ℝ → ℝ)) (s,e) :=
      (show ContinuousAt Q ((Prod.fst : ℝ × ℝ → ℝ) (s,e)) from hQ.continuousAt).comp continuousAt_fst
    have hJ : ContinuousAt J (s,e) :=
      hQ'.prodMk (continuousAt_axialLogSpectralLabel (hL (s,e) hm.1).ne')
    have hcov : ∀ᶠ p : ℝ × ℝ in 𝓝 (s,e), p ∈ S → (D ∘ Q) p.1 = 0 := by
      filter_upwards [hJ.tendsto.eventually hfor] with p hnear hp
      exact hnear (Complex.conj_ofReal _) hp.2
    have hzero := eventually_zero_of_log_condensation hp hDQ hcov
    intro W hW
    filter_upwards [hzero, hQ.continuousAt.tendsto.eventually (hrev W hW), isOpen_Ioo.mem_nhds hs]
      with u hu hv huI
    exact hv (hT j₀ u (Ioo_subset_Icc_self huI)).2.2.1 hu
  have hnormed (s : ℝ) (hs : s ∈ Icc L R) (ν : ℂ) (hν : ν ≠ 0)
      (hf : End.HasEigenvalue (T j₀ s).toLinearMap ν) :
      b*Real.exp (-s) ≤ normalizedResolventEnergy s ν ∧
        axialLogSpectralLabel (s,normalizedResolventEnergy s ν) = ν := by
    obtain ⟨_,_,hsa,hn,hp⟩ := hT j₀ s hs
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
    obtain ⟨W,hW,hw⟩ := hdrift s hm.1.1.1 ν₀ hν₀ hnC hm.2
    have hnear := hshared s e hp hloc W hW
    have hloc' : ∀ᶠ u : ℝ in 𝓝[>] s, u ∈ Ioo L R :=
      nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hloc : Ioo L R ∈ 𝓝 s)
    filter_upwards [hw,nhdsWithin_le_nhds hnear,hloc',self_mem_nhdsWithin] with u hu hν huI hsu
    obtain ⟨ν,hνW,hνne,hfν⟩ := hν
    let d := normalizedResolventEnergy u ν
    have hdu : d ≤ e-c*(u-s) := by
      simpa only [ν₀,normalizedResolventEnergy_axialLogSpectralLabel s e he.ne'] using hu ν hνW hfν
    have ⟨hlo,hlbl⟩ := hnormed u (Ioo_subset_Icc_self huI) ν hνne (hfν j₀)
    have hdc : d ≤ C := (hdu.trans (sub_le_self _ (mul_nonneg hc.le (sub_nonneg.mpr (show s ≤ u from hsu.le))))).trans
      hm.1.1.2.2
    refine ⟨d,⟨⟨⟨Ioo_subset_Icc_self huI,⟨(mul_pos hb (Real.exp_pos _)).le.trans hlo,hdc⟩⟩,hlo⟩,?_⟩,hdu⟩
    rw [show axialLogSpectralLabel (u,d) = ν from hlbl]
    exact hfν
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
  obtain ⟨ν,hνW,hνne,hfν⟩ := hν
  let d := normalizedResolventEnergy u ν
  have hd : d ∈ V ∩ Iio C := hQW (show (u,ν) ∈ Q ×ˢ W from ⟨hu,hνW⟩)
  have ⟨hlo,hlbl⟩ := hnormed u (Ioo_subset_Icc_self huI) ν hνne (hfν j₀)
  refine ⟨d,hd.1,⟨⟨⟨Ioo_subset_Icc_self huI,⟨(mul_pos hb (Real.exp_pos _)).le.trans hlo,hd.2.le⟩⟩,hlo⟩,?_⟩⟩
  rw [show axialLogSpectralLabel (u,d) = ν from hlbl]
  exact hfν

end PeriodicAcoustic
