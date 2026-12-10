import PeriodicAcoustic.Class37LayeredChannelWidth
import PeriodicAcoustic.Class37ConstantTransverseGap
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! Unfolding the second phase of the layered transverse estimate. The
finite branches may be reordered independently at each phase. No
measurable choice of these permutations is needed. -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal Matrix

namespace PeriodicAcoustic.Class37

private def unfoldedPhaseInterval (p : ℝ) (j : ℤ) : Set ℝ :=
  Ioc (p*(j : ℝ)) (p*((j : ℝ)+1))

private theorem unfoldedPhaseInterval_disjoint {p : ℝ} (hp : 0 < p) :
    Pairwise (fun j l : ℤ => Disjoint (unfoldedPhaseInterval p j) (unfoldedPhaseInterval p l)) := by
  intro j l hjl
  apply disjoint_left.mpr
  intro x hx hy
  change p*(j : ℝ) < x ∧ x ≤ p*((j : ℝ)+1) at hx
  change p*(l : ℝ) < x ∧ x ≤ p*((l : ℝ)+1) at hy
  rcases lt_or_gt_of_ne hjl with h|h
  · have h' : (j : ℝ)+1 ≤ (l : ℝ) := by exact_mod_cast (show j+1 ≤ l by omega)
    exact (not_lt_of_ge (hx.2.trans (mul_le_mul_of_nonneg_left h' hp.le))) hy.1
  · have h' : (l : ℝ)+1 ≤ (j : ℝ) := by exact_mod_cast (show l+1 ≤ j by omega)
    exact (not_lt_of_ge (hy.2.trans (mul_le_mul_of_nonneg_left h' hp.le))) hx.1

private theorem lintegral_shifted_phase (p : ℝ) (j : ℤ) (w : ℝ → ℝ≥0∞) (hw : Measurable w) :
    (∫⁻ η in Ioc 0 p, w (η+p*(j : ℝ))) =
      ∫⁻ v in unfoldedPhaseInterval p j, w v := by
  let T : ℝ ≃ᵐ ℝ := MeasurableEquiv.addRight (p*(j : ℝ))
  have hT : MeasurePreserving T (volume : Measure ℝ) volume :=
    measurePreserving_add_right volume (p*(j : ℝ))
  have hpre : T ⁻¹' unfoldedPhaseInterval p j = Ioc 0 p := by
    ext η
    change (p*(j : ℝ) < η+p*(j : ℝ) ∧ η+p*(j : ℝ) ≤ p*((j : ℝ)+1)) ↔ 0 < η ∧ η ≤ p
    rw [mul_add,mul_one]
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  have ht := (hT.restrict_preimage_emb T.measurableEmbedding (unfoldedPhaseInterval p j)).lintegral_comp hw
  rwa [hpre] at ht

/-- Nonnegative periodic lattice sums on a finite subset of labels are
bounded by the unfolded full-line integral. -/
theorem lintegral_finite_shifted_phase_sum_le {ι : Type*} [Fintype ι] (J : ι ↪ ℤ)
    {p : ℝ} (hp : 0 < p) (w : ℝ → ℝ≥0∞) (hw : Measurable w) :
    (∫⁻ η in Ioc 0 p, ∑ j : ι, w (η+p*(J j : ℝ))) ≤ ∫⁻ v, w v := by
  classical
  rw [lintegral_finsetSum Finset.univ (f := fun j η => w (η+p*(J j : ℝ)))
    (fun _ _ => hw.comp (measurable_id.add measurable_const))]
  simp_rw [lintegral_shifted_phase p _ w hw]
  let C (j : ι) := unfoldedPhaseInterval p (J j)
  have hdis : Pairwise (fun j l : ι => Disjoint (C j) (C l)) :=
    fun _ _ h => unfoldedPhaseInterval_disjoint hp (fun h' => h (J.injective h'))
  have hEq : (∫⁻ v in ⋃ j, C j, w v) = ∑ j, ∫⁻ v in C j, w v := by
    rw [lintegral_iUnion (s := C) (fun _ => measurableSet_Ioc) hdis w,tsum_fintype]
  change (∑ j, ∫⁻ v in C j, w v) ≤ ∫⁻ v, w v
  rw [← hEq]
  simpa only [Measure.restrict_univ] using
    (lintegral_mono_set (μ := volume) (f := w) (subset_univ (⋃ j, C j)))

/-- Uniform finite-branch section estimates pass to the total folded-phase
measure after unfolding. The branch labels may be permuted pointwise. -/
theorem volume_finite_branch_union_le_lintegral_unfolded {ι : Type*} [Fintype ι]
    (J : ι ↪ ℤ) {p : ℝ} (hp : 0 < p) (B : ι → Set (ℝ × ℝ))
    (hB : ∀ j, MeasurableSet (B j)) (w : ℝ → ℝ≥0∞) (hw : Measurable w)
    (hwidth : ∀ η ∈ Ioc 0 p, ∃ σ : Equiv.Perm ι, ∀ j,
      volume (Prod.mk η ⁻¹' B j) ≤ w (η+p*(J (σ j) : ℝ))) :
    ((volume.restrict (Ioc 0 p)).prod volume) (⋃ j, B j) ≤ ∫⁻ v, w v := by
  classical
  rw [Measure.prod_apply (MeasurableSet.iUnion hB)]
  refine le_trans ?_ (lintegral_finite_shifted_phase_sum_le J hp w hw)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with η hη
  obtain ⟨σ,hσ⟩ := hwidth η hη
  rw [preimage_iUnion]
  calc
    _ ≤ ∑' j, volume (Prod.mk η ⁻¹' B j) := measure_iUnion_le _
    _ = ∑ j, volume (Prod.mk η ⁻¹' B j) := tsum_fintype _
    _ ≤ ∑ j, w (η+p*(J (σ j) : ℝ)) := Finset.sum_le_sum (fun j _ => hσ j)
    _ = _ := Equiv.sum_comp σ fun j => w (η+p*(J j : ℝ))

open Class43

private def layeredFreeAnnulus (ν E g : ℝ) : Set (ℝ × ℝ) :=
  {z | |z.2^2+ν^2*z.1^2-E| < g}

private theorem layeredFreeAnnulus_measurable (ν E g : ℝ) :
    MeasurableSet (layeredFreeAnnulus ν E g) :=
  (isOpen_lt (by fun_prop : Continuous fun z : ℝ × ℝ => |z.2^2+ν^2*z.1^2-E|)
    continuous_const).measurableSet

private theorem layeredFreeAnnulus_volume_le {ν : ℝ} (hν : 0 < ν) (E : ℝ) {g : ℝ} (hg : 0 ≤ g) :
    volume (layeredFreeAnnulus ν E g) ≤ ENNReal.ofReal (2*Real.pi*g/ν) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![ν^2, 0; 0, 1]
  have hsym (i j : Fin 2) : M i j = M j i := by fin_cases i <;> fin_cases j <;> rfl
  have hpos : 0 < M 0 0 := by change 0 < ν^2; positivity
  have hdet : M.det = ν^2 := by simp [M,Matrix.det_fin_two]
  have hdet₀ : 0 < M.det := by rw [hdet]; positivity
  let T : (ℝ × ℝ) ≃ᵐ TransversePhase := (@MeasurableEquiv.finTwoArrow ℝ _).symm
  have hT : MeasurePreserving T (volume : Measure (ℝ × ℝ)) volume :=
    (volume_preserving_finTwoArrow ℝ).symm
  have hpre : layeredFreeAnnulus ν E g = T ⁻¹' transverseEnergyShell M E g := by
    ext z
    change |z.2^2+ν^2*z.1^2-E| < g ↔ |transverseQuadratic M ![z.1,z.2]-E| < g
    have henergy : transverseQuadratic M ![z.1,z.2] = z.2^2+ν^2*z.1^2 := by
      simp [transverseQuadratic,Fin.sum_univ_two,M]
      ring_nf
    rw [henergy]
  rw [hpre,hT.measure_preimage (transverseEnergyShell_measurable M E g).nullMeasurableSet]
  simpa only [hdet,Real.sqrt_sq hν.le] using transverseEnergyShell_volume_le M hsym hpos hdet₀ E hg

private def layeredNearShell (ν E L g : ℝ) : Set ℝ :=
  {v | |ν^2*v^2-E| ≤ 2*(L+g)}

private theorem layeredNearShell_measurable (ν E L g : ℝ) :
    MeasurableSet (layeredNearShell ν E L g) :=
  (isClosed_le (by fun_prop : Continuous fun v : ℝ => |ν^2*v^2-E|) continuous_const).measurableSet

private theorem layeredNearShell_volume_le {ν : ℝ} (hν : 0 < ν) (E : ℝ) {L g : ℝ}
    (hL : 0 ≤ L) (hg : 0 < g) :
    volume (layeredNearShell ν E L g) ≤ ENNReal.ofReal (2*Real.sqrt (6*(L+g)/ν^2)) := by
  let f : ℝ → ℝ := fun t => ν^2*t
  have ha : 0 < ν^2 := by positivity
  have hLg : 0 < L+g := by linarith
  have hs : layeredNearShell ν E L g ⊆ squareChannelBad f E (3*(L+g)) := by
    intro v hv
    change |ν^2*v^2-E| ≤ 2*(L+g) at hv
    exact hv.trans_lt (by linarith)
  have hu := volume_squareChannelBad_le_sqrt f (E := E) ha (g := 3*(L+g)) (by positivity)
    (fun s t _ _ => by dsimp only [f]; ring_nf; rfl)
  refine (measure_mono hs).trans (hu.trans_eq ?_)
  congr 2
  ring_nf

private def layeredChannelWidthMajorant (a b ν E L g : ℝ) (v : ℝ) : ℝ≥0∞ :=
  (layeredNearShell ν E L g).indicator (fun _ => ENNReal.ofReal (2*Real.sqrt (2*g/a))) v +
    ENNReal.ofReal (4*Real.sqrt b/a) * volume (Prod.mk v ⁻¹' layeredFreeAnnulus ν E g)

private theorem layeredChannelWidthMajorant_measurable (a b ν E L g : ℝ) :
    Measurable (layeredChannelWidthMajorant a b ν E L g) :=
  (measurable_const.indicator (layeredNearShell_measurable ν E L g)).add
    (measurable_const.mul (measurable_measure_prodMk_left (layeredFreeAnnulus_measurable ν E g)))

private theorem volume_squareChannelBad_le_layered_majorant
    (f : ℝ → ℝ) {a b ν E L g : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hL : 0 ≤ L) (hg : 0 < g)
    (hlo : ∀ s t : ℝ, 0 ≤ s → s ≤ t → a*(t-s) ≤ f t-f s)
    (hhi : ∀ t : ℝ, 0 ≤ t → f t-f 0 ≤ b*t)
    (v : ℝ) (hbase : |f 0-ν^2*v^2| ≤ L) :
    volume (squareChannelBad f E g) ≤ layeredChannelWidthMajorant a b ν E L g v := by
  by_cases hn : v ∈ layeredNearShell ν E L g
  · exact (volume_squareChannelBad_le_sqrt f ha hg.le hlo).trans (by
      unfold layeredChannelWidthMajorant
      rw [indicator_of_mem hn]
      exact le_self_add)
  have hn' : 2*(L+g) < |ν^2*v^2-E| := lt_of_not_ge hn
  by_cases hμ : ν^2*v^2 ≤ E
  · rw [abs_of_nonpos (sub_nonpos.mpr hμ)] at hn'
    have h := volume_squareChannelBad_le_free_of_below f ha hb hg hL hlo hhi hbase (by linarith)
    exact h.trans (by unfold layeredChannelWidthMajorant; exact le_add_of_nonneg_left bot_le)
  · rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge hμ))] at hn'
    rw [squareChannelBad_eq_empty_of_above f ha hlo hbase (by linarith),measure_empty]
    exact bot_le

private theorem lintegral_layeredChannelWidthMajorant_le
    {a b ν E L g : ℝ} (hν : 0 < ν) (hL : 0 ≤ L) (hg : 0 < g) :
    (∫⁻ v, layeredChannelWidthMajorant a b ν E L g v) ≤
      ENNReal.ofReal (2*Real.sqrt (2*g/a)) * ENNReal.ofReal (2*Real.sqrt (6*(L+g)/ν^2)) +
        ENNReal.ofReal (4*Real.sqrt b/a) * ENNReal.ofReal (2*Real.pi*g/ν) := by
  unfold layeredChannelWidthMajorant
  rw [lintegral_add_left (measurable_const.indicator (layeredNearShell_measurable ν E L g)),
    lintegral_indicator_const (layeredNearShell_measurable ν E L g),
    lintegral_const_mul _ (measurable_measure_prodMk_left (layeredFreeAnnulus_measurable ν E g)),
    ← Measure.prod_apply (layeredFreeAnnulus_measurable ν E g)]
  gcongr
  · exact layeredNearShell_volume_le hν E hL hg
  · exact layeredFreeAnnulus_volume_le hν E hg.le

/-- Quantitative C036 phase-unfolding estimate for a finite family of
channel branches. Its bound is independent of the cutoff size and E.
The attached free labels may be reordered at each second phase. -/
theorem volume_layered_finite_branches_le
    {ι : Type*} [Fintype ι] (J : ι ↪ ℤ) {p a b ν E L g : ℝ}
    (hp : 0 < p) (ha : 0 < a) (hb : 0 < b) (hν : 0 < ν) (hL : 0 ≤ L) (hg : 0 < g)
    (f : ι → ℝ × ℝ → ℝ) (hf : ∀ j, Measurable (f j))
    (hlo : ∀ j η s t, 0 ≤ s → s ≤ t → a*(t-s) ≤ f j (η,t)-f j (η,s))
    (hhi : ∀ j η t, 0 ≤ t → f j (η,t)-f j (η,0) ≤ b*t)
    (hbase : ∀ η ∈ Ioc 0 p, ∃ σ : Equiv.Perm ι, ∀ j,
      |f j (η,0)-ν^2*(η+p*(J (σ j) : ℝ))^2| ≤ L) :
    ((volume.restrict (Ioc 0 p)).prod volume) {z | ∃ j, |f j (z.1,z.2^2)-E| < g} ≤
      ENNReal.ofReal (2*Real.sqrt (2*g/a)) * ENNReal.ofReal (2*Real.sqrt (6*(L+g)/ν^2)) +
        ENNReal.ofReal (4*Real.sqrt b/a) * ENNReal.ofReal (2*Real.pi*g/ν) := by
  let B (j : ι) : Set (ℝ × ℝ) := {z | |f j (z.1,z.2^2)-E| < g}
  have hB (j : ι) : MeasurableSet (B j) := by
    have hshift : Measurable (fun z : ℝ × ℝ => f j (z.1,z.2^2)-E) :=
      ((hf j).comp (measurable_fst.prodMk (measurable_snd.pow_const 2))).sub measurable_const
    exact measurableSet_lt (continuous_abs.measurable.comp hshift) measurable_const
  rw [show {z : ℝ × ℝ | ∃ j, |f j (z.1,z.2^2)-E| < g} = ⋃ j, B j by ext; simp [B]]
  refine (volume_finite_branch_union_le_lintegral_unfolded J hp B hB _
    (layeredChannelWidthMajorant_measurable a b ν E L g) ?_).trans
    (lintegral_layeredChannelWidthMajorant_le hν hL hg)
  intro η hη
  obtain ⟨σ,hσ⟩ := hbase η hη
  exact ⟨σ,fun j => volume_squareChannelBad_le_layered_majorant (fun t => f j (η,t))
    ha hb hL hg (hlo j η) (hhi j η) _ (hσ j)⟩

end PeriodicAcoustic.Class37

