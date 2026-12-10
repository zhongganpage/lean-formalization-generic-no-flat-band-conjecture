import PeriodicAcoustic.FiniteSpectralExtrema
import PeriodicAcoustic.LimitCollisionSlope
import PeriodicAcoustic.ParametricSpectralCluster
import PeriodicAcoustic.PhysicalCollisionPersistence

/-! Passage of rescaled drift to the upper energy of a finite spectral
cluster in a limit of physical resolvents. -/

noncomputable section

open Set Filter Module Polynomial
open scoped Topology

namespace PeriodicAcoustic

/-- A reference-resolvent eigenvalue rewritten on the logarithmic energy
scale, with the reference shift included. -/
def normalizedResolventEnergy (t : ℝ) (ν : ℂ) : ℝ :=
  Real.exp (-t) / ν.re

/-- A normalized energy carried by a nonzero eigenvalue of the chosen
physical reference resolvent. -/
def NormalizedResolventPresent {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) (t E : ℝ) : Prop :=
  ∃ ν : ℂ, ν ≠ 0 ∧ End.HasEigenvalue T.toLinearMap ν ∧ E = normalizedResolventEnergy t ν

private theorem continuousAt_clusterCoeff {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {d : ℕ} (M : Z → Matrix (Fin d) (Fin d) ℂ) {z : Z}
    (hM : ∀ i j, AnalyticAt ℂ (fun x => M x i j) z) (n : ℕ) :
    ContinuousAt (fun x => (M x).charpoly.coeff n) z := by
  classical
  by_cases h : n ≤ d
  · have hcoeff (x : Z) := (M x).charpoly_coeff_eq_sum_minors (d-n) (by simp)
    simp only [Fintype.card_fin, Nat.sub_sub_self h] at hcoeff
    simp_rw [hcoeff]
    apply AnalyticAt.continuousAt (𝕜 := ℂ)
    apply analyticAt_const.mul
    apply Finset.analyticAt_fun_sum
    intro s _
    simp only [Matrix.det_apply']
    apply Finset.analyticAt_fun_sum
    intro σ _
    exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ (fun i _ => hM _ _))
  · have hcoeff (x : Z) : (M x).charpoly.coeff n = 0 := coeff_eq_zero_of_natDegree_lt
      (by simpa [(M x).charpoly_natDegree_eq_dim] using Nat.lt_of_not_ge h)
    simp_rw [hcoeff]
    exact continuousAt_const

/-- A common local rescaled drift on a dense family of physical
approximants descends to every eigenvalue of the limiting cluster.
Degenerate clusters are handled by the maximum normalized energy.
The drift neighborhoods of the approximants may vary with the tensor,
the parameter, and the central energy. -/
theorem limit_resolventCluster_eventually_right_drop
    {X H : Type*} [TopologicalSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : Set X} {x : X} (hx : x ∈ closure A) (T : X → ℝ → H →L[ℂ] H)
    {V : Set ℝ} (hV : IsOpen V) {t₀ : ℝ} (ht₀ : t₀ ∈ V)
    (hTc : ∀ y t, t ∈ V → ContinuousAt (Function.uncurry T) (y,t))
    (hTcompact : IsCompactOperator (T x t₀)) (hTsa : IsSelfAdjoint (T x t₀))
    {ν₀ : ℂ} (hν₀ : 0 < ν₀.re) (he₀ : End.HasEigenvalue (T x t₀).toLinearMap ν₀)
    {δ c : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c)
    (hdrift : ∀ y ∈ A, ∀ t ∈ V, ∀ E : ℝ,
      E ∈ Metric.ball (normalizedResolventEnergy t₀ ν₀) δ →
      NormalizedResolventPresent (T y t) t E →
      ∀ᶠ p : ℝ × ℝ in 𝓝 (t,E), t ≤ p.1 →
        NormalizedResolventPresent (T y p.1) p.1 p.2 →
        c / Real.exp (-t) * (Real.exp (-t) - Real.exp (-p.1)) ≤ E - p.2) :
    ∃ W ∈ 𝓝 ν₀, ∀ᶠ u : ℝ in 𝓝[>] t₀, ∀ ν ∈ W,
      End.HasEigenvalue (T x u).toLinearMap ν →
      normalizedResolventEnergy u ν ≤ normalizedResolventEnergy t₀ ν₀ - (c/2)*(u-t₀) := by
  let O := H →L[ℂ] H
  let F := Function.uncurry T
  let μ₀ := normalizedResolventEnergy t₀ ν₀
  let o₀ := F (x,t₀)
  have hνne : ν₀ ≠ 0 := fun h => hν₀.ne' (by simp [h])
  obtain ⟨d,M,hM0,hMa,hmatch⟩ := exists_parametric_matrix_cluster (id : O → O) o₀ ν₀
    hνne analyticAt_id hTcompact hTsa
  let P (p : X × ℝ) := (M (F p)).charpoly
  have hPmonic (p : X × ℝ) : (P p).Monic := Matrix.charpoly_monic _
  have hPdeg (p : X × ℝ) : (P p).natDegree = d := by
    simp only [P, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have he₀root : (P (x,t₀)).IsRoot ν₀ := (hmatch.self_of_nhds.mp he₀)
  have hd : 0 < d := by
    by_contra! hd
    have hdeg : (P (x,t₀)).natDegree = 0 := by rw [hPdeg]; omega
    have hPone := eq_one_of_monic_natDegree_zero (hPmonic (x,t₀)) hdeg
    rw [hPone] at he₀root
    simp at he₀root
  have hFc : ContinuousAt F (x,t₀) := hTc x t₀ ht₀
  have hf' : ContinuousAt (F ∘ (Prod.fst : (X × ℝ) × ℂ → X × ℝ)) ((x,t₀),ν₀) := by
    have hf₀ : ContinuousAt F
        ((Prod.fst : (X × ℝ) × ℂ → X × ℝ) ((x,t₀),ν₀)) := hFc
    exact hf₀.comp continuousAt_fst
  have hchartMap : ContinuousAt (fun q : (X × ℝ) × ℂ => (F q.1,q.2)) ((x,t₀),ν₀) :=
    hf'.prodMk continuousAt_snd
  obtain ⟨U,hU,W,hW,hUW⟩ := mem_nhds_prod_iff.mp (hchartMap.tendsto.eventually hmatch)
  have hμc : ContinuousAt (fun q : (X × ℝ) × ℂ => normalizedResolventEnergy q.1.2 q.2)
      ((x,t₀),ν₀) := by
    have hn : ContinuousAt (fun q : (X × ℝ) × ℂ => Real.exp (-q.1.2)) ((x,t₀),ν₀) := by fun_prop
    have hden : ContinuousAt (fun q : (X × ℝ) × ℂ => q.2.re) ((x,t₀),ν₀) := by fun_prop
    exact hn.div hden hν₀.ne'
  obtain ⟨U',hU',W',hW',hUW'⟩ := mem_nhds_prod_iff.mp
    (hμc.tendsto.eventually (Metric.ball_mem_nhds μ₀ hδ))
  let R := ‖ν₀‖ + 1
  let W₀ := W ∩ (W' ∩ {ν | 0 < ν.re ∧ ‖ν‖ < R})
  have hW₀ : W₀ ∈ 𝓝 ν₀ := inter_mem hW (inter_mem hW' (inter_mem
    (Complex.continuous_re.continuousAt.tendsto.eventually (lt_mem_nhds hν₀))
    (continuous_norm.continuousAt.tendsto.eventually (gt_mem_nhds (lt_add_one _)))))
  have hroot := hFc.tendsto.eventually
    (eventually_charpoly_roots_at_scalar M hM0 (fun i j => (hMa i j).continuousAt) hW₀)
  have hentry := hFc.tendsto.eventually
    (eventually_all.mpr fun i => eventually_all.mpr fun j => (hMa i j).eventually_analyticAt)
  have hbV : ∀ᶠ p : X × ℝ in 𝓝 (x,t₀), p.2 ∈ V :=
    continuousAt_snd.tendsto.eventually (hV.mem_nhds ht₀)
  have hbox : ∀ᶠ p : X × ℝ in 𝓝 (x,t₀),
      p ∈ U ∧ p ∈ U' ∧ p.2 ∈ V ∧
        (∀ i j, AnalyticAt ℂ (fun o => M o i j) (F p)) ∧
        ∀ w ∈ (P p).roots, w ∈ W₀ := by
    filter_upwards [show ∀ᶠ p in 𝓝 (x,t₀), p ∈ U from hU,
      show ∀ᶠ p in 𝓝 (x,t₀), p ∈ U' from hU', hbV, hentry, hroot] with p hp hp' hpV hpA hpR
    exact ⟨hp,hp',hpV,hpA,fun w hw => hpR w ((mem_roots (hPmonic p).ne_zero).mp hw)⟩
  obtain ⟨U₁,hU₁,I,hI,hUI⟩ := mem_nhds_prod_iff.mp hbox
  obtain ⟨Q,hQ,hQo,hxQ⟩ := mem_nhds_iff.mp hU₁
  obtain ⟨a,b,hab,hIab⟩ := mem_nhds_iff_exists_Ioo_subset.mp hI
  let J := Ioo a b
  have hJ : IsOpen J := isOpen_Ioo
  let score (z : ℂ) := -z.re
  let C (p : X × ℝ) := spectralRootMaximum (P p) score
  let E (p : X × ℝ) := Real.exp (-p.2)/(-C p)
  have hgood (p : X × ℝ) (hp : p ∈ Q ×ˢ J) := hUI (show p ∈ U₁ ×ˢ I from ⟨hQ hp.1,hIab hp.2⟩)
  have hnegative (p : X × ℝ) (hp : p ∈ Q ×ˢ J) : 0 < -C p := by
    obtain ⟨w,hw,hC⟩ := spectralRootMaximum_attained (hPmonic p) ((hPdeg p).symm ▸ hd) score
    simpa only [C,hC,score,neg_neg] using ((hgood p hp).2.2.2.2 w hw).2.2.1
  have hroot'_ne (w : ℂ) (hw : w ∈ W₀) : w ≠ 0 :=
    fun h => hw.2.2.1.ne' (by simp [h])
  have hspec (p : X × ℝ) (hp : p ∈ Q ×ˢ J) :
      E p ∈ Metric.ball μ₀ δ ∧ NormalizedResolventPresent (F p) p.2 (E p) := by
    obtain ⟨w,hw,hC⟩ := spectralRootMaximum_attained (hPmonic p) ((hPdeg p).symm ▸ hd) score
    have hw₀ := (hgood p hp).2.2.2.2 w hw
    have he : E p = normalizedResolventEnergy p.2 w := by simp only [E,C,hC,score,neg_neg,normalizedResolventEnergy]
    exact ⟨he ▸ hUW' (show (p,w) ∈ U' ×ˢ W' from ⟨(hgood p hp).2.1,hw₀.2.1⟩),
      w,hroot'_ne w hw₀,(hUW (show (p,w) ∈ U ×ˢ W from ⟨(hgood p hp).1,hw₀.1⟩)).mpr
        ((mem_roots (hPmonic p).ne_zero).mp hw),he⟩
  have hEc (p : X × ℝ) (hp : p ∈ Q ×ˢ J) : ContinuousAt E p := by
    have hCc : ContinuousAt C p := by
      apply spectralRootMaximum_tendsto P (P p) hd (R := R) (L := 1) zero_le_one score W₀
      · exact fun w hw => hw.2.2.2.le
      · intro w _ z _
        rw [one_mul]
        simpa only [score, neg_sub_neg, abs_sub_comm z.re w.re, Complex.sub_re] using
          Complex.abs_re_le_norm (w-z)
      · exact hPmonic p
      · exact hPdeg p
      · exact (hgood p hp).2.2.2.2
      · have hQevt : ∀ᶠ q : X × ℝ in 𝓝 p, q ∈ Q ×ˢ J := (hQo.prod hJ).mem_nhds hp
        exact hQevt.mono fun q hq => ⟨hPmonic q,hPdeg q,(hgood q hq).2.2.2.2⟩
      · intro n
        exact ((continuousAt_clusterCoeff M (hgood p hp).2.2.2.1 n).comp
          (f := F) (hTc p.1 p.2 (hgood p hp).2.2.1)).tendsto
    exact ((Real.continuous_exp.comp (continuous_neg.comp continuous_snd)).continuousAt.div
      hCc.neg (hnegative p hp).ne')
  have hcenter : E (x,t₀) = μ₀ := by
    obtain ⟨w,hw,hC⟩ := spectralRootMaximum_attained (hPmonic (x,t₀)) ((hPdeg _).symm ▸ hd) score
    have hw' : w = ν₀ := by
      by_contra hne
      have hne' : {z : ℂ | z ≠ w} ∈ 𝓝 ν₀ :=
        (isOpen_ne_fun continuous_id continuous_const).mem_nhds (Ne.symm hne)
      exact (eventually_charpoly_roots_at_scalar M hM0 (fun i j => (hMa i j).continuousAt)
        hne').self_of_nhds w ((mem_roots (hPmonic (x,t₀)).ne_zero).mp hw) rfl
    simp only [E,C,hC,score,neg_neg,μ₀,normalizedResolventEnergy,hw']
  refine ⟨W₀,hW₀,?_⟩
  have htime : ∀ᶠ u : ℝ in 𝓝[>] t₀, u ∈ J ∧ t₀ < u := by
    have hJevt : ∀ᶠ u : ℝ in 𝓝[>] t₀, u ∈ J := nhdsWithin_le_nhds (hJ.mem_nhds hab)
    exact hJevt.and self_mem_nhdsWithin
  filter_upwards [htime] with u hu ν hν he
  have huJ : Icc t₀ u ⊆ J := fun _ ht => ⟨hab.1.trans_le ht.1,ht.2.trans_lt hu.1.2⟩
  have : (𝓝[A] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  have hcEnd (t : ℝ) (ht : t ∈ J) :
      Tendsto (fun y => E (y,t)) (𝓝[A] x) (𝓝 (E (x,t))) :=
    ((hEc (x,t) ⟨hxQ,ht⟩).comp (f := fun y => (y,t))
      (continuousAt_id.prodMk continuousAt_const)).tendsto.mono_left nhdsWithin_le_nhds
  have hdrop : E (x,u) ≤ E (x,t₀) - (c/2)*(u-t₀) := by
    apply limit_logarithmic_drop_of_local_rescaled_drift (l := 𝓝[A] x) (f := fun y t => E (y,t))
      (F := fun t => E (x,t)) hu.2.le hc (hcEnd t₀ hab) (hcEnd u hu.1)
    filter_upwards [show ∀ᶠ y in 𝓝[A] x, y ∈ A from self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hQo.mem_nhds hxQ)] with y hyA hyQ
    have hEyt (t : ℝ) (ht : t ∈ J) : ContinuousAt (fun s => E (y,s)) t :=
      (hEc (y,t) ⟨hyQ,ht⟩).comp (f := fun s => (y,s)) (continuousAt_const.prodMk continuousAt_id)
    refine ⟨fun t ht => (hEyt t (huJ ht)).continuousWithinAt,?_⟩
    intro t ht
    have htJ := huJ (Ico_subset_Icc_self ht)
    have htE := hspec (y,t) ⟨hyQ,htJ⟩
    have hlocal := hdrift y hyA t (hgood (y,t) ⟨hyQ,htJ⟩).2.2.1 (E (y,t)) htE.1 htE.2
    have hmap : ContinuousAt (fun s : ℝ => (s,E (y,s))) t :=
      continuousAt_id.prodMk (hEyt t htJ)
    filter_upwards [nhdsWithin_le_nhds (hmap.tendsto.eventually hlocal),
      self_mem_nhdsWithin] with s hs hts
    intro hsI
    exact hs (show t < s from hts).le (hspec (y,s) ⟨hyQ,huJ hsI⟩).2
  have huQ : (x,u) ∈ Q ×ˢ J := ⟨hxQ,hu.1⟩
  have hνroot := (hUW (show ((x,u),ν) ∈ U ×ˢ W from ⟨(hgood (x,u) huQ).1,hν.1⟩)).mp he
  have hscore := score_le_spectralRootMaximum ((mem_roots (hPmonic (x,u)).ne_zero).mpr hνroot) score
  have hden : -C (x,u) ≤ ν.re := by
    change -ν.re ≤ C (x,u) at hscore
    linarith only [hscore]
  have hmax : normalizedResolventEnergy u ν ≤ E (x,u) :=
    div_le_div_of_nonneg_left (Real.exp_pos _).le (hnegative (x,u) huQ) hden
  rw [hcenter] at hdrop
  exact hmax.trans hdrop

end PeriodicAcoustic
