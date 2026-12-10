import PeriodicAcoustic.PhysicalAffineCluster
import PeriodicAcoustic.FiniteClusterResultant
import PeriodicAcoustic.CollisionCondensation
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Analysis.Real.Cardinality

/-! Local persistence of two-phase collisions under a real affine perturbation. -/

noncomputable section

open Set Filter Module
open scoped Topology

namespace PeriodicAcoustic

/-- Every root remains near a scalar matrix's eigenvalue, uniformly over the roots.
The conclusion also applies to a cluster of dimension zero. -/
theorem eventually_charpoly_roots_at_scalar {X : Type*} [TopologicalSpace X]
    {s : X} {μ : ℂ} {n : ℕ} (M : X → Matrix (Fin n) (Fin n) ℂ)
    (h0 : M s = μ • 1) (hc : ∀ i j, ContinuousAt (fun z => M z i j) s)
    {V : Set ℂ} (hV : V ∈ 𝓝 μ) :
    ∀ᶠ t in 𝓝 s, ∀ w : ℂ, (M t).charpoly.IsRoot w → w ∈ V := by
  classical
  obtain ⟨r,hr,hrV⟩ := Metric.mem_nhds_iff.mp hV
  let b (i : Fin n) (t : X) :=
    (∑ j ∈ Finset.univ.erase i, ‖M t i j‖) + dist (M t i i) μ
  have hb (i : Fin n) : ContinuousAt (b i) s := by
    dsimp [b]
    fun_prop (disch := apply hc)
  have hb0 (i : Fin n) : b i s = 0 := by
    have ho : ∑ j ∈ Finset.univ.erase i, ‖M s i j‖ = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      simp [h0, Ne.symm (Finset.ne_of_mem_erase hj)]
    dsimp only [b]
    rw [ho]
    simp [h0]
  have hsmall : ∀ᶠ t in 𝓝 s, ∀ i, b i t < r := eventually_all.mpr fun i =>
    (hb i).tendsto.eventually (gt_mem_nhds ((hb0 i).symm ▸ hr))
  filter_upwards [hsmall] with t ht
  intro w hw
  have he : End.HasEigenvalue (M t).toLin' w := by
    rwa [End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
  obtain ⟨i,hi⟩ := eigenvalue_mem_ball he
  apply hrV
  exact (dist_triangle w (M t i i) μ).trans_lt
    ((add_le_add (Metric.mem_closedBall.mp hi) le_rfl).trans_lt (ht i))

/-- A condensation point forces every nearby pair of analytic cluster matrices
to have a common root, even where the root changes multiplicity. -/
theorem collisionCondensation_eventually_common_root {S : Set (ℝ × ℝ)} {s E : ℝ}
    (hp : (s,E) ∈ collisionCondensation S) {m n : ℕ}
    (M : ℝ → Matrix (Fin m) (Fin m) ℂ) (N : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ i j, AnalyticAt ℝ (fun t => M t i j) s)
    (hN : ∀ i j, AnalyticAt ℝ (fun t => N t i j) s)
    (hcov : ∀ᶠ p : ℝ × ℝ in 𝓝 (s,E), p ∈ S →
      ∃ e : ℂ, (M p.1).charpoly.IsRoot e ∧ (N p.1).charpoly.IsRoot e) :
    ∀ᶠ t in 𝓝 s, ∃ e : ℂ, (M t).charpoly.IsRoot e ∧ (N t).charpoly.IsRoot e := by
  have hm : ∀ᶠ x in 𝓝 s, ∀ i j, AnalyticAt ℝ (fun t => M t i j) x :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => (hM i j).eventually_analyticAt
  have hn : ∀ᶠ x in 𝓝 s, ∀ i j, AnalyticAt ℝ (fun t => N t i j) x :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => (hN i j).eventually_analyticAt
  obtain ⟨r,hr,ha⟩ := Metric.mem_nhds_iff.mp (hm.and hn)
  let U := Metric.ball s r
  obtain ⟨V,hV,hVo,hsV⟩ := eventually_nhds_iff.mp hcov
  have hrU : U ∈ 𝓝 s := Metric.ball_mem_nhds s hr
  filter_upwards [hrU] with t ht
  by_contra hdis
  have hct := finiteCluster_collisions_countable (U := U) (convex_ball s r).isPreconnected M N
    (fun i j x hx => (ha hx).1 i j) (fun i j x hx => (ha hx).2 i j) ht hdis
  apply hp (V ∩ Prod.fst ⁻¹' U) (hVo.inter (Metric.isOpen_ball.preimage continuous_fst))
    ⟨hsV,Metric.mem_ball_self hr⟩
  apply hct.mono
  rintro _ ⟨p,⟨⟨hv,hu⟩,hm'⟩,rfl⟩
  exact ⟨hu,hV p hv hm'⟩

/-- The Sylvester resultant vanishes identically on a parameter neighborhood. -/
theorem collisionCondensation_eventually_resultant_zero {S : Set (ℝ × ℝ)} {s E : ℝ}
    (hp : (s,E) ∈ collisionCondensation S) {m n : ℕ}
    (M : ℝ → Matrix (Fin m) (Fin m) ℂ) (N : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ i j, AnalyticAt ℝ (fun t => M t i j) s)
    (hN : ∀ i j, AnalyticAt ℝ (fun t => N t i j) s)
    (hcov : ∀ᶠ p : ℝ × ℝ in 𝓝 (s,E), p ∈ S →
      ∃ e : ℂ, (M p.1).charpoly.IsRoot e ∧ (N p.1).charpoly.IsRoot e) :
    ∀ᶠ t in 𝓝 s, (M t).charpoly.resultant (N t).charpoly = 0 := by
  filter_upwards [collisionCondensation_eventually_common_root hp M N hM hN hcov] with t ht
  exact (resultant_eq_zero_iff_common_root (M t).charpoly_monic.ne_zero).mpr ht

private abbrev affineT (A B : Field) (hA : BoundedField A) (hB : BoundedField B) (k : Phase)
    (t : ℝ) := complexAffineResolvent A B hA hB k (t : ℂ)

/-- A real affine fibre has a finite analytic cluster chart at each
nonzero reference-resolvent energy. -/
theorem real_affine_cluster (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (k : Phase) (s : ℝ) {μ : ℂ} (hμ : μ ≠ 0) {a : ℝ} (ha : 0 < a)
    (hell : RealElliptic (affineField A B s) a)
    (hs : ∀ x i j, affineField A B s x i j = affineField A B s x j i) :
    ∃ (d : ℕ) (M : ℝ → Matrix (Fin d) (Fin d) ℂ),
      M s = μ • 1 ∧ (∀ i j, AnalyticAt ℝ (fun t => M t i j) s) ∧
      ∀ᶠ p : ℝ × ℂ in 𝓝 (s,μ),
        End.HasEigenvalue (affineT A B hA hB k p.1).toLinearMap p.2 ↔ (M p.1).charpoly.IsRoot p.2 := by
  let T := complexAffineResolvent A B hA hB k
  have hc : IsCompactOperator (T (s : ℂ)) := by
    dsimp [T]; rw [complexAffineResolvent_real A B hA hB k s ha hell]
    exact isCompactOperator_fibreResolvent _ _ _ _ _ _
  have hsa : IsSelfAdjoint (T (s : ℂ)) := by
    dsimp [T]; rw [complexAffineResolvent_real A B hA hB k s ha hell]
    exact fibreResolvent_isSelfAdjoint _ _ hs _ _ _ _
  obtain ⟨d,M,hm0,hm,hp⟩ := exists_matrix_cluster_of_compact_symmetric T (s : ℂ) μ hμ
    (analyticAt_complexAffineResolvent A B hA hB k s ha hell) hc hsa
  refine ⟨d,fun t => M (t : ℂ),hm0,fun i j => ?_,?_⟩
  · exact ((hm i j).restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt s)
  · have h : ContinuousAt (fun p : ℝ × ℂ => ((p.1 : ℂ),p.2)) (s,μ) :=
      (Complex.continuous_ofReal.continuousAt.comp continuousAt_fst).prodMk continuousAt_snd
    exact h.tendsto.eventually hp

private theorem common_root_of_parameter_accumulation {S : Set (ℝ × ℝ)} {s E : ℝ}
    (hacc : ∃ᶠ p : ℝ × ℝ in 𝓝 (s,E), p ∈ S ∧ p.1 ≠ s) {m n : ℕ}
    (M : ℝ → Matrix (Fin m) (Fin m) ℂ) (N : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ i j, AnalyticAt ℝ (fun t => M t i j) s)
    (hN : ∀ i j, AnalyticAt ℝ (fun t => N t i j) s)
    (hcov : ∀ᶠ p : ℝ × ℝ in 𝓝 (s,E), p ∈ S →
      ∃ e : ℂ, (M p.1).charpoly.IsRoot e ∧ (N p.1).charpoly.IsRoot e) :
    ∀ᶠ t in 𝓝 s, ∃ e : ℂ, (M t).charpoly.IsRoot e ∧ (N t).charpoly.IsRoot e := by
  let f (t : ℝ) := (M t).charpoly.resultant (N t).charpoly m n
  have hr (t : ℝ) : f t = 0 ↔ ∃ e : ℂ, (M t).charpoly.IsRoot e ∧ (N t).charpoly.IsRoot e := by
    simpa [f, Matrix.charpoly_natDegree_eq_dim] using
      (resultant_eq_zero_iff_common_root (q := (N t).charpoly) ((M t).charpoly_monic.ne_zero))
  have ha : AnalyticAt ℝ f s := analyticOnNhd_resultant (U := {s}) _ _
    (analyticOnNhd_charpoly_coeff M (fun i j x hx => (mem_singleton_iff.mp hx) ▸ hM i j))
    (analyticOnNhd_charpoly_coeff N (fun i j x hx => (mem_singleton_iff.mp hx) ▸ hN i j)) m n
    s (mem_singleton s)
  apply Eventually.mono _ (fun t ht => (hr t).mp ht)
  apply ha.frequently_zero_iff_eventually_zero.mp
  intro hne
  have hn := continuousAt_fst (p := (s,E)) |>.tendsto.eventually (eventually_nhdsWithin_iff.mp hne)
  exact hacc ((hn.and hcov).mono fun p ⟨hne',hc⟩ ⟨hp,hps⟩ => (hne' hps) ((hr p.1).mpr (hc hp)))

/-- Every neighborhood of an accumulation energy contains a shared physical energy
for each sufficiently close real parameter. Ellipticity and symmetry are required
on a parameter neighborhood. -/
theorem affine_two_phase_collision_persists_of_accumulation (A B : Field) (hA : BoundedField A)
    (hB : BoundedField B) (k l : Phase) {S : Set (ℝ × ℝ)} {s E : ℝ}
    (hp : ∃ᶠ p : ℝ × ℝ in 𝓝 (s,E), p ∈ S ∧ p.1 ≠ s)
    (hS : ∀ p ∈ S, Present (affineField A B p.1) k p.2 ∧ Present (affineField A B p.1) l p.2)
    (hE : 0 ≤ E) (hadm : ∀ᶠ t in 𝓝 s, ∃ a > 0, RealElliptic (affineField A B t) a)
    (hsym : ∀ᶠ t in 𝓝 s, ∀ x i j, affineField A B t x i j = affineField A B t x j i)
    {V : Set ℝ} (hV : V ∈ 𝓝 E) :
    ∀ᶠ t in 𝓝 s, ∃ e ∈ V, Present (affineField A B t) k e ∧ Present (affineField A B t) l e := by
  let μ := ((E : ℂ) + 1)⁻¹
  have he0 : (E : ℂ) + 1 ≠ 0 := by exact_mod_cast (show E + 1 ≠ 0 by linarith)
  have hμ : μ ≠ 0 := inv_ne_zero he0
  obtain ⟨a,ha,hell⟩ := hadm.self_of_nhds
  obtain ⟨m,M,hM0,hM,hMiff⟩ := real_affine_cluster A B hA hB k s hμ ha hell hsym.self_of_nhds
  obtain ⟨n,N,_,hN,hNiff⟩ := real_affine_cluster A B hA hB l s hμ ha hell hsym.self_of_nhds
  let hpolys := hMiff.and hNiff
  let f (p : ℝ × ℝ) : ℝ × ℂ := (p.1, ((p.2 : ℂ)+1)⁻¹)
  have hf : ContinuousAt f (s,E) := continuousAt_fst.prodMk
    (((Complex.continuous_ofReal.continuousAt.comp continuousAt_snd).add continuousAt_const).inv₀ he0)
  have henergy : ∀ᶠ p : ℝ × ℝ in 𝓝 (s,E), -1 < p.2 := continuousAt_snd.tendsto.eventually
    (lt_mem_nhds (show (-1 : ℝ) < E by linarith))
  have hcov : ∀ᶠ p : ℝ × ℝ in 𝓝 (s,E), p ∈ S →
      ∃ w : ℂ, (M p.1).charpoly.IsRoot w ∧ (N p.1).charpoly.IsRoot w := by
    filter_upwards [hf.tendsto.eventually hpolys, continuousAt_fst.tendsto.eventually hadm, henergy]
      with p hchar had hpos
    intro hmem
    obtain ⟨b,hb,hbe⟩ := had
    have he : (p.2 : ℂ) + 1 ≠ 0 := by exact_mod_cast (show p.2 + 1 ≠ 0 by linarith)
    have hpq (j : Phase) (hpr : Present (affineField A B p.1) j p.2) :
        End.HasEigenvalue (affineT A B hA hB j p.1).toLinearMap ((p.2 : ℂ)+1)⁻¹ := by
      dsimp only [affineT]; rw [complexAffineResolvent_real A B hA hB j p.1 hb hbe]
      exact (present_iff_fibreResolvent_eigenvalue _ _ b hb hbe j p.2 he).mp hpr
    exact ⟨_,hchar.1.mp (hpq k (hS p hmem).1),hchar.2.mp (hpq l (hS p hmem).2)⟩
  have hroot := common_root_of_parameter_accumulation hp M N hM hN hcov
  obtain ⟨U,hU,W,hW,hUW⟩ := mem_nhds_prod_iff.mp hpolys
  let g (z : ℂ) : ℝ := z⁻¹.re - 1
  have hg : ContinuousAt g μ := (Complex.continuous_re.continuousAt.comp
    (continuousAt_id.inv₀ hμ)).sub continuousAt_const
  have hg0 : g μ = E := by
    dsimp only [g,μ]; rw [inv_inv,Complex.add_re,Complex.one_re,Complex.ofReal_re,add_sub_cancel_right]
  have hgV : ∀ᶠ z in 𝓝 μ, g z ∈ V := hg.tendsto.eventually (hg0.symm ▸ hV)
  have hwin : W ∩ {z | g z ∈ V} ∩ {z : ℂ | z ≠ 0} ∈ 𝓝 μ :=
    inter_mem (inter_mem hW hgV) ((isOpen_ne_fun continuous_id continuous_const).mem_nhds hμ)
  have hloc := eventually_charpoly_roots_at_scalar M hM0 (fun i j => (hM i j).continuousAt) hwin
  filter_upwards [hroot,hU,hloc,hadm,hsym] with t ht htU htNear htA hts
  obtain ⟨w,hwM,hwN⟩ := ht
  obtain ⟨⟨hwW,hwV⟩,hw0⟩ := htNear w hwM
  have heigs := hUW (show (t,w) ∈ U ×ˢ W from ⟨htU,hwW⟩)
  obtain ⟨b,hb,hbe⟩ := htA
  have hreal (j : Phase) : affineT A B hA hB j t =
      fibreResolvent _ (affineField_bounded A B hA hB t) b hb hbe j :=
    complexAffineResolvent_real A B hA hB j t hb hbe
  have hsa := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (fibreResolvent_isSelfAdjoint _ (affineField_bounded A B hA hB t) hts b hb hbe k)
  have hwk := heigs.1.mpr hwM
  rw [hreal] at hwk
  have hwr : (w.re : ℂ) = w := Complex.conj_eq_iff_re.mp (hsa.conj_eigenvalue_eq_self hwk)
  have hi : ((g w : ℝ) : ℂ) + 1 = w⁻¹ := by
    have hc : (((w⁻¹).re : ℝ) : ℂ) = w⁻¹ := by rw [← hwr]; simp
    simpa [g] using hc
  have hpres (j : Phase) (hej : End.HasEigenvalue (affineT A B hA hB j t).toLinearMap w) :
      Present (affineField A B t) j (g w) := by
    apply (present_iff_fibreResolvent_eigenvalue _ _ b hb hbe j (g w) (hi ▸ inv_ne_zero hw0)).mpr
    rw [hi,inv_inv,← hreal]
    exact hej
  exact ⟨g w,hwV,hpres k (heigs.1.mpr hwM),hpres l (heigs.2.mpr hwN)⟩

/-- Condensation in distinct parameter values implies persistence in every energy neighborhood. -/
theorem affine_two_phase_collision_persists (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (k l : Phase) {S : Set (ℝ × ℝ)} {s E : ℝ} (hp : (s,E) ∈ collisionCondensation S)
    (hS : ∀ p ∈ S, Present (affineField A B p.1) k p.2 ∧ Present (affineField A B p.1) l p.2)
    (hE : 0 ≤ E) (hadm : ∀ᶠ t in 𝓝 s, ∃ a > 0, RealElliptic (affineField A B t) a)
    (hsym : ∀ᶠ t in 𝓝 s, ∀ x i j, affineField A B t x i j = affineField A B t x j i)
    {V : Set ℝ} (hV : V ∈ 𝓝 E) :
    ∀ᶠ t in 𝓝 s, ∃ e ∈ V, Present (affineField A B t) k e ∧ Present (affineField A B t) l e := by
  apply affine_two_phase_collision_persists_of_accumulation A B hA hB k l _ hS hE hadm hsym hV
  intro h
  obtain ⟨U,hU,ho,hu⟩ := eventually_nhds_iff.mp h
  apply hp U ho hu
  apply (countable_singleton s).mono
  rintro _ ⟨p,⟨hu',hs'⟩,rfl⟩
  exact not_ne_iff.mp (fun hps => hU p hu' ⟨hs',hps⟩)

/-- Joint-neighborhood version for use with local estimates on both parameter and energy. -/
theorem affine_two_phase_collision_persists_joint (A B : Field) (hA : BoundedField A)
    (hB : BoundedField B) (k l : Phase) {S : Set (ℝ × ℝ)} {s E : ℝ}
    (hp : (s,E) ∈ collisionCondensation S)
    (hS : ∀ p ∈ S, Present (affineField A B p.1) k p.2 ∧ Present (affineField A B p.1) l p.2)
    (hE : 0 ≤ E) (hadm : ∀ᶠ t in 𝓝 s, ∃ a > 0, RealElliptic (affineField A B t) a)
    (hsym : ∀ᶠ t in 𝓝 s, ∀ x i j, affineField A B t x i j = affineField A B t x j i)
    {P : ℝ × ℝ → Prop} (hP : ∀ᶠ p in 𝓝 (s,E), P p) :
    ∀ᶠ t in 𝓝 s, ∃ e, P (t,e) ∧ Present (affineField A B t) k e ∧ Present (affineField A B t) l e := by
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hP
  filter_upwards [hU,affine_two_phase_collision_persists A B hA hB k l hp hS hE hadm hsym hV]
    with t ht h
  obtain ⟨e,he,hk,hl⟩ := h
  exact ⟨e,hUV (show (t,e) ∈ U ×ˢ V from ⟨ht,he⟩),hk,hl⟩

/-- A compact parameter-energy window meets only finitely many collision parameters
when the parameter projection of all two-phase collisions on a surrounding
parameter set is countable. The window can have arbitrary compact shape. -/
theorem affine_two_phase_collision_finite_on_compact (A B : Field)
    (hA : BoundedField A) (hB : BoundedField B) (k l : Phase)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) {J : Set ℝ}
    (hJ : ∀ p ∈ K, J ∈ 𝓝 p.1)
    (hE : ∀ p ∈ K, 0 ≤ p.2)
    (hadm : ∀ t ∈ J, ∃ a > 0, RealElliptic (affineField A B t) a)
    (hsym : ∀ t ∈ J, ∀ x i j, affineField A B t x i j = affineField A B t x j i)
    (hcount : {t ∈ J | ∃ e, Present (affineField A B t) k e ∧ Present (affineField A B t) l e}.Countable) :
    (Prod.fst '' {p ∈ K | Present (affineField A B p.1) k p.2 ∧ Present (affineField A B p.1) l p.2}).Finite := by
  classical
  let S : Set (ℝ × ℝ) := {p | Present (affineField A B p.1) k p.2 ∧ Present (affineField A B p.1) l p.2}
  have hloc (p : K) : ∀ᶠ q in 𝓝 p.1, ¬ (q ∈ S ∧ q.1 ≠ p.1.1) := by
    by_contra h
    have hfreq : ∃ᶠ q in 𝓝 p.1, q ∈ S ∧ q.1 ≠ p.1.1 := h
    have he := affine_two_phase_collision_persists_of_accumulation A B hA hB k l hfreq (fun _ hx => hx)
      (hE _ p.2) (Eventually.mono (hJ _ p.2) hadm) (Eventually.mono (hJ _ p.2) hsym)
      (V := univ) univ_mem
    obtain ⟨b,c,hbc,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp (he.and (hJ _ p.2))
    apply (not_le_of_gt (hbc.1.trans hbc.2))
    apply Cardinal.Real.Ioo_countable_iff.mp (hcount.mono ?_)
    intro t ht
    have hte := hi ht
    obtain ⟨e,_,hk,hl⟩ := hte.1
    exact ⟨hte.2,e,hk,hl⟩
  choose U hU ho hu using (fun p : K => eventually_nhds_iff.mp (hloc p))
  obtain ⟨F,hF⟩ := hK.elim_finite_subcover U ho (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hu ⟨x,hx⟩⟩)
  apply (F.finite_toSet.image (fun p : K => p.1.1)).subset
  rintro _ ⟨q,⟨hq,hpres⟩,rfl⟩
  obtain ⟨p,hp,hqp⟩ := mem_iUnion₂.mp (hF hq)
  exact ⟨p,hp,not_ne_iff.mp fun hn => hU p q hqp ⟨hpres,Ne.symm hn⟩⟩

end PeriodicAcoustic
