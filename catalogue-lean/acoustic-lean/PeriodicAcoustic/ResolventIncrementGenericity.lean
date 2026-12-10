import PeriodicAcoustic.IncrementGraphResolvent
import PeriodicAcoustic.PanelResolventGap
import PeriodicAcoustic.AffineCollisionContinuation

/-! All-energy generic exclusion for a nonnegative increment whose
negative resolvent admits a bounded full-graph lift. -/

noncomputable section

open Set Filter
open scoped Topology BigOperators InnerProductSpace

namespace PeriodicAcoustic

variable {ι : Type*}

/-- At every nonnegative rescaled energy some comparison phase has an
invertible pencil on the mass space. The phase collection may be infinite. -/
def IncrementPanelSeparates {K : Field} {k : ι → Phase} {b : ℝ}
    (R : ∀ j, IncrementGraphResolvent K (k j) b) : Prop :=
  ∀ μ ≥ 0, ∃ j, IsUnit (1 - ((μ+b : ℝ) : ℂ) • (R j).physical)

/-- The mass-space test multiplies the usual spectral pencil of the
negative reference resolvent by a positive scalar. -/
theorem incrementPanelSeparates_of_resolventSpectrum {K : Field} {k : ι → Phase} {b : ℝ}
    (hb : 0 < b) (R : ∀ j, IncrementGraphResolvent K (k j) b)
    (hsep : ∀ μ ≥ 0, ∃ j, (μ+b)⁻¹ ∉ spectrum ℝ (R j).physical) : IncrementPanelSeparates R := by
  intro μ hμ
  obtain ⟨j,hj⟩ := hsep μ hμ
  let r := μ+b
  have hr : r ≠ 0 := (add_pos_of_nonneg_of_pos hμ hb).ne'
  have hs : IsUnit (algebraMap ℝ (CellL2 →L[ℂ] CellL2) r⁻¹ - (R j).physical) :=
    spectrum.notMem_iff.mp hj
  have hu : IsUnit (algebraMap ℝ (CellL2 →L[ℂ] CellL2) r) := (isUnit_iff_ne_zero.mpr hr).map _
  refine ⟨j,?_⟩
  have he : algebraMap ℝ (CellL2 →L[ℂ] CellL2) r *
      (algebraMap ℝ (CellL2 →L[ℂ] CellL2) r⁻¹ - (R j).physical) =
        1 - (r : ℂ) • (R j).physical := by
    rw [mul_sub,← map_mul,mul_inv_cancel₀ hr,map_one,← Algebra.smul_def]
    rfl
  exact he ▸ hu.mul hs

/-- Compactness picks a finite set of phases separating a bounded rescaled window. -/
private theorem compact_incrementSubpanel {K : Field} {k : ι → Phase} {b M : ℝ}
    (R : ∀ j, IncrementGraphResolvent K (k j) b) (j₀ : ι)
    (hsep : ∀ μ ∈ Icc 0 M, ∃ j, IsUnit (1 - ((μ+b : ℝ) : ℂ) • (R j).physical)) :
    ∃ J : Finset ι, j₀ ∈ J ∧ ∀ μ ∈ Icc 0 M,
      ∃ j : J, IsUnit (1 - ((μ+b : ℝ) : ℂ) • (R j.1).physical) := by
  classical
  let U (j : ι) : Set ℝ := {μ | IsUnit (1 - ((μ+b : ℝ) : ℂ) • (R j).physical)}
  have hU (j : ι) : IsOpen (U j) :=
    (Units.isOpen (R := CellL2 →L[ℂ] CellL2)).preimage (continuous_const.sub
      ((Complex.continuous_ofReal.comp (continuous_id.add continuous_const)).smul continuous_const))
  obtain ⟨J,hJ⟩ := isCompact_Icc.elim_finite_subcover U hU
    (fun μ hμ => mem_iUnion.mpr (hsep μ hμ))
  refine ⟨insert j₀ J,Finset.mem_insert_self ..,fun μ hμ => ?_⟩
  obtain ⟨j,hj,hu⟩ := mem_iUnion₂.mp (hJ hμ)
  exact ⟨⟨j,Finset.mem_insert_of_mem hj⟩,hu⟩

/-- Countability on a bounded rescaled slab from a finite comparison panel. -/
theorem positiveIncrement_finitePanelCollisions_countable_below_of_resolvent [Fintype ι] (A K : Field)
    (hA : BoundedField A) (hK : BoundedField K)
    (hAs : ∀ x i j, A x i j = A x j i) (hKs : ∀ x i j, K x i j = K x j i)
    {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a) (hpsd : RealElliptic K 0)
    (k : ι → Phase) (j₀ : ι) {b : ℝ} (hb : 0 < b)
    (R : ∀ j, IncrementGraphResolvent K (k j) b) {M : ℝ} (hM : 0 ≤ M)
    (hsep : ∀ μ ∈ Icc 0 M, ∃ j, IsUnit (1 - ((μ+b : ℝ) : ℂ) • (R j).physical)) :
    {s ∈ Ioi (0 : ℝ) | ∃ E, s⁻¹ * E + s⁻¹ ≤ M ∧ PanelPresent (affineField A K s) k E}.Countable := by
  classical
  let H (j : ι) := axialBackgroundOperator A hA (ContinuousLinearMap.id ℂ CellL2) (k j)
  let c := min a 1
  have hc : 0 < c := lt_min ha zero_lt_one
  have hI : ComplexCoercive (ContinuousLinearMap.id ℂ CellL2) 1 := by
    intro x
    change 1 * ‖x‖^2 ≤ RCLike.re (inner ℂ x x)
    rw [one_mul,norm_sq_eq_re_inner (𝕜 := ℂ)]
  have hH (j : ι) : ComplexCoercive (H j) c := axialBackgroundOperator_coercive A hA _ hell hI (k j)
  let Cj (j : ι) := 2*max 1 (‖H j‖/c)
  have hCj (j : ι) : 0 < Cj j := mul_pos (by norm_num) (zero_lt_one.trans_le (le_max_left ..))
  let C := 1 + ∑ j,Cj j
  have hC : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ => (hCj j).le)
  have hCb (j : ι) : Cj j ≤ C := (Finset.single_le_sum (fun j _ => (hCj j).le)
    (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one)
  let L := 1 + (M+b)*(∑ j,‖(R j).graph‖)
  have hL : 0 < L := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun j _ => norm_nonneg ((R j).graph)))
  let F (j : ι) (μ : ℝ) : CellL2 →L[ℂ] CellL2 := 1 - ((μ+b : ℝ) : ℂ) • (R j).physical
  have hF (j : ι) : Continuous (F j) := continuous_const.sub
    ((Complex.continuous_ofReal.comp (continuous_id.add continuous_const)).smul continuous_const)
  obtain ⟨ε,hε,hEGap⟩ := compact_panel_operator_lower_bound F hF isCompact_Icc hsep
  let δ := b*ε^2/L
  have hδ : 0 < δ := by dsimp [δ]; positivity
  apply positiveIncrement_panelCollisions_countable_below_of_drift A K hA hK ha hell hpsd hAs hKs k j₀
    (div_pos hδ hC)
  intro r μ hr hrμ hμM
  have hμ₀ : 0 ≤ μ := hr.le.trans hrμ
  obtain ⟨j,hj⟩ := hEGap μ ⟨hμ₀,hμM⟩
  have hLb : 1 + |μ+b| * ‖(R j).graph‖ ≤ L := by
    rw [abs_of_nonneg (add_nonneg hμ₀ hb.le)]
    have hRj := Finset.single_le_sum (f := fun i => ‖(R i).graph‖) (fun i _ => norm_nonneg ((R i).graph))
      (Finset.mem_univ j)
    exact add_le_add_right (mul_le_mul (add_le_add_left hμM b) hRj (norm_nonneg ((R j).graph)) (by positivity)) _
  have hd := rescaled_local_drift_of_central_lower K A hK hA hKs hAs hpsd ha hell (k j)
    (H j) rfl hc (hH j) hr hrμ hδ
    (incrementResolvent_gap_le_rescaled_energy K hK hpsd (k j) hb (R j) hr.le hc hε hL hj hLb (H j) (hH j))
  filter_upwards [hd] with p hp hpr hpres
  have hcoef : (δ/C)/r*(r-p.1) ≤ (δ/Cj j)/r*(r-p.1) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_left hδ.le (hCj j) (hCb j)) hr.le) (sub_nonneg.mpr hpr)
  exact hcoef.trans (hp hpr (hpres j))

/-- A bounded slab needs separation only over that slab, and the separating
phase may be chosen from an arbitrary collection. -/
theorem positiveIncrement_panelCollisions_countable_below_of_resolvent (A K : Field)
    (hA : BoundedField A) (hK : BoundedField K)
    (hAs : ∀ x i j, A x i j = A x j i) (hKs : ∀ x i j, K x i j = K x j i)
    {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a) (hpsd : RealElliptic K 0)
    (k : ι → Phase) (j₀ : ι) {b : ℝ} (hb : 0 < b)
    (R : ∀ j, IncrementGraphResolvent K (k j) b) {M : ℝ} (hM : 0 ≤ M)
    (hsep : ∀ μ ∈ Icc 0 M, ∃ j, IsUnit (1 - ((μ+b : ℝ) : ℂ) • (R j).physical)) :
    {s ∈ Ioi (0 : ℝ) | ∃ E, s⁻¹ * E + s⁻¹ ≤ M ∧ PanelPresent (affineField A K s) k E}.Countable := by
  obtain ⟨J,hj₀,hJ⟩ := compact_incrementSubpanel R j₀ hsep
  refine (positiveIncrement_finitePanelCollisions_countable_below_of_resolvent A K hA hK hAs hKs
    ha hell hpsd (fun j : J => k j.1) ⟨j₀,hj₀⟩ hb (fun j => R j.1) hM hJ).mono ?_
  rintro s ⟨hs,E,hE,hpresent⟩
  exact ⟨hs,E,hE,fun j => hpresent j.1⟩

/-- Countability on the positive ray for an arbitrary separating phase collection. -/
theorem positiveIncrement_panelCollisions_countable_of_resolvent (A K : Field)
    (hA : BoundedField A) (hK : BoundedField K)
    (hAs : ∀ x i j, A x i j = A x j i) (hKs : ∀ x i j, K x i j = K x j i)
    {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a) (hpsd : RealElliptic K 0)
    (k : ι → Phase) (j₀ : ι) {b : ℝ} (hb : 0 < b)
    (R : ∀ j, IncrementGraphResolvent K (k j) b) (hsep : IncrementPanelSeparates R) :
    {s ∈ Ioi (0 : ℝ) | ∃ E, PanelPresent (affineField A K s) k E}.Countable := by
  let S (n : ℕ) := {s ∈ Ioi (0 : ℝ) | ∃ E, s⁻¹ * E + s⁻¹ ≤ (n : ℝ) + 1 ∧
    PanelPresent (affineField A K s) k E}
  have hS (n : ℕ) : (S n).Countable :=
    positiveIncrement_panelCollisions_countable_below_of_resolvent A K hA hK hAs hKs ha hell hpsd
      k j₀ hb R (by positivity) (fun μ hμ => hsep μ hμ.1)
  apply (countable_iUnion hS).mono
  rintro s ⟨hs,E,hE⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (s⁻¹ * E + s⁻¹)
  exact mem_iUnion.mpr ⟨n,hs,E,by linarith only [hn],hE⟩

/-- Parameters at which the pure divergence form is uniformly elliptic. -/
def incrementEllipticityDomain (A K : Field) : Set ℝ :=
  {s | ∃ a > 0, RealElliptic (affineField A K s) a}

theorem incrementEllipticityDomain_isOpen (A K : Field) {B : ℝ} (hB : 0 ≤ B)
    (hKbound : ∀ x (v : Phase), |∑ i, ∑ j, K x i j*(v i*v j)| ≤ B * (∑ i, v i^2)) :
    IsOpen (incrementEllipticityDomain A K) := by
  rw [isOpen_iff_mem_nhds]
  rintro s ⟨a,ha,h⟩
  filter_upwards [eventually_affine_elliptic_of_pointwise_quadratic A K s a B ha hB h hKbound] with t ht
  exact ⟨a/2,by positivity,ht⟩

/-- Countability on the entire admissible interval of a pure-divergence
adjustment. This includes increments of variable rank and shape. -/
theorem increment_panelCollisions_countable_of_resolvent (A K : Field)
    (hA : BoundedField A) (hK : BoundedField K)
    (hAs : ∀ x i j, A x i j = A x j i) (hKs : ∀ x i j, K x i j = K x j i)
    (hpsd : RealElliptic K 0) {B : ℝ} (hB : 0 ≤ B)
    (hKbound : ∀ x (v : Phase), |∑ i, ∑ j, K x i j*(v i*v j)| ≤ B * (∑ i, v i^2))
    (k : ι → Phase) (j₀ : ι) {b : ℝ} (hb : 0 < b)
    (R : ∀ j, IncrementGraphResolvent K (k j) b) (hsep : IncrementPanelSeparates R) :
    {s ∈ incrementEllipticityDomain A K | ∃ E, PanelPresent (affineField A K s) k E}.Countable := by
  classical
  let J := incrementEllipticityDomain A K
  let D (q : ℚ) : Set ℝ := if (q : ℝ) ∈ J then (fun d : ℝ => (q : ℝ)+d) ''
      {d ∈ Ioi (0 : ℝ) | ∃ E, PanelPresent (affineField (affineField A K q) K d) k E} else ∅
  have hD (q : ℚ) : (D q).Countable := by
    by_cases hq : (q : ℝ) ∈ J
    · obtain ⟨a,ha,hell⟩ := show ∃ a > 0, RealElliptic (affineField A K q) a from hq
      have hs (x : Cell) (i j : Fin 3) : affineField A K q x i j = affineField A K q x j i := by
        simp only [affineField,hAs x i j,hKs x i j]
      have hc := positiveIncrement_panelCollisions_countable_of_resolvent (affineField A K q) K
        (affineField_bounded A K hA hK _) hK hs hKs ha hell hpsd k j₀ hb R hsep
      simpa only [D,hq,ite_true] using hc.image (fun d : ℝ => (q : ℝ)+d)
    · simp [D,hq]
  apply (countable_iUnion hD).mono
  rintro s ⟨hs,E,hp⟩
  obtain ⟨l,u,hlu,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((incrementEllipticityDomain_isOpen A K hB hKbound).mem_nhds hs)
  obtain ⟨q,hql,hqs⟩ := exists_rat_btwn hlu.1
  have hq : (q : ℝ) ∈ J := hsub ⟨hql,hqs.trans hlu.2⟩
  have he : affineField (affineField A K q) K (s-q) = affineField A K s := by
    funext x i j
    simp only [affineField]
    ring
  refine mem_iUnion.mpr ⟨q,?_⟩
  simp only [D,hq,ite_true]
  exact ⟨s-(q : ℝ),⟨sub_pos.mpr hqs,E,he.symm ▸ hp⟩,by ring⟩

/-- For an arbitrary separating phase collection and a fixed base tensor,
only finitely many parameters in a compact admissible interval can have a
common energy below a fixed bound. Each compactness neighborhood needs only
a finite panel separating one bounded rescaled window. -/
theorem increment_panelCollisions_finite_below_of_resolvent (A K : Field)
    (hA : BoundedField A) (hK : BoundedField K)
    (hAs : ∀ x i j, A x i j = A x j i) (hKs : ∀ x i j, K x i j = K x j i)
    (hpsd : RealElliptic K 0) {B : ℝ} (hB : 0 ≤ B)
    (hKbound : ∀ x (v : Phase), |∑ i, ∑ j, K x i j*(v i*v j)| ≤ B * (∑ i, v i^2))
    (k : ι → Phase) (j₀ : ι) {b : ℝ} (hb : 0 < b)
    (R : ∀ j, IncrementGraphResolvent K (k j) b) (hsep : IncrementPanelSeparates R)
    (s₀ s₁ M : ℝ) (hI : Icc s₀ s₁ ⊆ incrementEllipticityDomain A K) :
    {s ∈ Icc s₀ s₁ | ∃ E ≤ M, PanelPresent (affineField A K s) k E}.Finite := by
  classical
  let W := Icc s₀ s₁ ×ˢ Icc 0 M
  let S : Set (ℝ × ℝ) := {p | PanelPresent (affineField A K p.1) k p.2}
  have ho := incrementEllipticityDomain_isOpen A K hB hKbound
  have hloc (p : W) : ∀ᶠ z in 𝓝 p.1, ¬ (z ∈ S ∧ z.1 ≠ p.1.1) := by
    by_contra h
    let s := p.1.1
    let E := p.1.2
    have hfreq : ∃ᶠ z in 𝓝 (s,E), z ∈ S ∧ z.1 ≠ s := h
    have hJ := ho.mem_nhds (hI p.2.1)
    obtain ⟨l,u,hlu,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hJ
    obtain ⟨q,hql,hqs⟩ := exists_rat_btwn hlu.1
    obtain ⟨a,ha,hell⟩ := hsub (show (q : ℝ) ∈ Ioo l u from ⟨hql,hqs.trans hlu.2⟩)
    let A₀ := affineField A K q
    have hAs₀ (x : Cell) (i j : Fin 3) : A₀ x i j = A₀ x j i := by
      simp only [A₀,affineField,hAs x i j,hKs x i j]
    have htranslate (t : ℝ) : affineField A₀ K (t-q) = affineField A K t := by
      funext x i j
      simp only [A₀,affineField]
      ring
    let d := s - (q : ℝ)
    have hd : 0 < d := sub_pos.mpr hqs
    let N := d⁻¹ * E + d⁻¹ + 1
    have hE : 0 ≤ E := p.2.2.1
    have hN : 0 < N := by dsimp [N]; positivity
    obtain ⟨J,hj₀,hs⟩ := compact_incrementSubpanel R j₀
      (fun μ (hμ : μ ∈ Icc 0 N) => hsep μ hμ.1)
    let k₁ (j : J) := k j.1
    let S₁ : Set (ℝ × ℝ) := {z | PanelPresent (affineField A K z.1) k₁ z.2}
    have hf₁ : ∃ᶠ z in 𝓝 (s,E), z ∈ S₁ ∧ z.1 ≠ s :=
      hfreq.mono (fun z hz => ⟨fun j => hz.1 j.1,hz.2⟩)
    have hcount := positiveIncrement_finitePanelCollisions_countable_below_of_resolvent A₀ K
      (affineField_bounded A K hA hK q) hK hAs₀ hKs ha hell hpsd k₁ ⟨j₀,hj₀⟩ hb
      (fun j => R j.1) hN.le hs
    let f (z : ℝ × ℝ) := (z.1-(q : ℝ))⁻¹ * z.2 + (z.1-(q : ℝ))⁻¹
    have hinn : ContinuousAt (fun z : ℝ × ℝ => (z.1-(q : ℝ))⁻¹) (s,E) :=
      (continuousAt_fst.sub continuousAt_const).inv₀ hd.ne'
    have hf : ContinuousAt f (s,E) := (hinn.mul continuousAt_snd).add hinn
    have hsmall : f (s,E) < N := lt_add_one _
    have hpos : ∀ᶠ z : ℝ × ℝ in 𝓝 (s,E), 0 < z.1-(q : ℝ) :=
      (continuousAt_fst.sub continuousAt_const).tendsto.eventually (lt_mem_nhds hd)
    have hnear : ∀ᶠ z : ℝ × ℝ in 𝓝 (s,E), 0 < z.1-(q : ℝ) ∧ f z < N :=
      hpos.and (hf.tendsto.eventually (gt_mem_nhds hsmall))
    obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hnear
    have hpersist := affine_panel_collision_persists_of_accumulation A K hA hK k₁ ⟨j₀,hj₀⟩
      hf₁ (fun _ h => h) hE hJ
      (Eventually.of_forall (fun t x i j => by simp only [affineField,hAs x i j,hKs x i j])) hV
    obtain ⟨l',u',hlu',hint⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hpersist.and hU)
    apply (not_le_of_gt (hlu'.1.trans hlu'.2))
    apply Cardinal.Real.Ioo_countable_iff.mp ((hcount.image (fun t : ℝ => (q : ℝ)+t)).mono ?_)
    intro t ht
    obtain ⟨⟨e,he,hpresent⟩,htU⟩ := hint ht
    obtain ⟨htq,hbound⟩ := hUV (show (t,e) ∈ U ×ˢ V from ⟨htU,he⟩)
    exact ⟨t-(q : ℝ),⟨htq,e,hbound.le,(htranslate t).symm ▸ hpresent⟩,by ring⟩
  choose U hU hOpen hself using fun p : W => eventually_nhds_iff.mp (hloc p)
  obtain ⟨J,hJ⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact W).elim_finite_subcover U hOpen
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hself ⟨x,hx⟩⟩)
  apply (J.finite_toSet.image (fun p : W => p.1.1)).subset
  rintro s ⟨hs,E,hEM,hpres⟩
  obtain ⟨a,ha,hell⟩ := hI hs
  have hE := present_nonneg ha.le (affineField_bounded A K hA hK s) hell (hpres j₀)
  obtain ⟨p,hp,hw⟩ := mem_iUnion₂.mp (hJ (show (s,E) ∈ W from ⟨hs,hE,hEM⟩))
  exact ⟨p,hp,not_ne_iff.mp fun hn => hU p (s,E) hw ⟨hpres,Ne.symm hn⟩⟩

/-- The flat-band parameters form a subset of the countable collision set
for the phase collection on the full ellipticity domain. -/
theorem increment_flat_parameters_countable_of_resolvent (A K : Field)
    (hA : BoundedField A) (hK : BoundedField K)
    (hAs : ∀ x i j, A x i j = A x j i) (hKs : ∀ x i j, K x i j = K x j i)
    (hpsd : RealElliptic K 0) {B : ℝ} (hB : 0 ≤ B)
    (hKbound : ∀ x (v : Phase), |∑ i, ∑ j, K x i j*(v i*v j)| ≤ B * (∑ i, v i^2))
    (k : ι → Phase) (j₀ : ι) {b : ℝ} (hb : 0 < b)
    (R : ∀ j, IncrementGraphResolvent K (k j) b) (hsep : IncrementPanelSeparates R) :
    {s ∈ incrementEllipticityDomain A K | ¬ NoFlatOn (affineField A K s) univ}.Countable := by
  apply (increment_panelCollisions_countable_of_resolvent A K hA hK hAs hKs hpsd hB hKbound k j₀ hb R hsep).mono
  rintro s ⟨hs,hbad⟩
  rw [noFlatOn_iff_not_flat] at hbad
  push Not at hbad
  obtain ⟨E,_,hflat⟩ := hbad
  exact ⟨hs,E,fun j => hflat (k j)⟩

/-- Only finitely many parameters in a compact admissible interval can
have a flat band below a prescribed energy ceiling. -/
theorem increment_flat_parameters_finite_below_of_resolvent (A K : Field)
    (hA : BoundedField A) (hK : BoundedField K)
    (hAs : ∀ x i j, A x i j = A x j i) (hKs : ∀ x i j, K x i j = K x j i)
    (hpsd : RealElliptic K 0) {B : ℝ} (hB : 0 ≤ B)
    (hKbound : ∀ x (v : Phase), |∑ i, ∑ j, K x i j*(v i*v j)| ≤ B * (∑ i, v i^2))
    (k : ι → Phase) (j₀ : ι) {b : ℝ} (hb : 0 < b)
    (R : ∀ j, IncrementGraphResolvent K (k j) b) (hsep : IncrementPanelSeparates R)
    (s₀ s₁ M : ℝ) (hI : Icc s₀ s₁ ⊆ incrementEllipticityDomain A K) :
    {s ∈ Icc s₀ s₁ | ¬ NoFlatOn (affineField A K s) (Iic M)}.Finite := by
  apply (increment_panelCollisions_finite_below_of_resolvent A K hA hK hAs hKs hpsd hB hKbound
    k j₀ hb R hsep s₀ s₁ M hI).subset
  rintro s ⟨hs,hbad⟩
  rw [noFlatOn_iff_not_flat] at hbad
  push Not at hbad
  obtain ⟨E,hEM,hflat⟩ := hbad
  exact ⟨hs,E,hEM,fun j => hflat (k j)⟩

end PeriodicAcoustic
