import PeriodicAcoustic.PhysicalCollisionPersistence
import PeriodicAcoustic.FinitePhaseResultant

/-! Physical spectral persistence for a finite panel of real Bloch fibres. -/

noncomputable section

open Set Filter Module
open scoped Topology ComplexConjugate

namespace PeriodicAcoustic

variable {ι : Type*} [Fintype ι]

/-- Each real fibre in the given panel has the same weak eigenvalue. -/
def PanelPresent (A : Field) (k : ι → Phase) (E : ℝ) : Prop :=
  ∀ j, Present A (k j) E

/-- Accumulation at distinct adjustment parameters forces a shared energy
for the whole panel at each nearby parameter. -/
theorem affine_panel_collision_persists_of_accumulation (A B : Field) (hA : BoundedField A)
    (hB : BoundedField B) (k : ι → Phase) (j₀ : ι) {S : Set (ℝ × ℝ)} {s E : ℝ}
    (hp : ∃ᶠ p : ℝ × ℝ in 𝓝 (s,E), p ∈ S ∧ p.1 ≠ s)
    (hS : ∀ p ∈ S, PanelPresent (affineField A B p.1) k p.2)
    (hE : 0 ≤ E) (hadm : ∀ᶠ t in 𝓝 s, ∃ a > 0, RealElliptic (affineField A B t) a)
    (hsym : ∀ᶠ t in 𝓝 s, ∀ x i j, affineField A B t x i j = affineField A B t x j i)
    {V : Set ℝ} (hV : V ∈ 𝓝 E) :
    ∀ᶠ t in 𝓝 s, ∃ e ∈ V, PanelPresent (affineField A B t) k e := by
  classical
  let μ := ((E : ℂ)+1)⁻¹
  have he₀ : (E : ℂ)+1 ≠ 0 := by exact_mod_cast (show E+1 ≠ 0 by linarith)
  have hμ : μ ≠ 0 := inv_ne_zero he₀
  obtain ⟨a,ha,hell⟩ := hadm.self_of_nhds
  choose d M hM0 hMA hMI using fun j => real_affine_cluster A B hA hB (k j) s hμ ha hell hsym.self_of_nhds
  have hpolys := eventually_all.mpr hMI
  obtain ⟨U,hU,W,hW,hUW⟩ := mem_nhds_prod_iff.mp hpolys
  let T (j : ι) (t : ℝ) := complexAffineResolvent A B hA hB (k j) (t : ℂ)
  let g (z : ℂ) : ℝ := z⁻¹.re-1
  have hreal (j : ι) (t : ℝ) {b : ℝ} (hb : 0 < b) (ht : RealElliptic (affineField A B t) b) :
      T j t = fibreResolvent _ (affineField_bounded A B hA hB t) b hb ht (k j) :=
    complexAffineResolvent_real A B hA hB (k j) t hb ht
  have hg : ContinuousAt g μ :=
    (Complex.continuous_re.continuousAt.comp (continuousAt_id.inv₀ hμ)).sub continuousAt_const
  have hg₀ : g μ = E := by
    dsimp only [g,μ]
    rw [inv_inv,Complex.add_re,Complex.one_re,Complex.ofReal_re,add_sub_cancel_right]
  have hgV : ∀ᶠ z in 𝓝 μ, g z ∈ V := hg.tendsto.eventually (hg₀.symm ▸ hV)
  have hwin : W ∩ {z | g z ∈ V} ∩ {z : ℂ | z ≠ 0} ∈ 𝓝 μ :=
    inter_mem (inter_mem hW hgV) ((isOpen_ne_fun continuous_id continuous_const).mem_nhds hμ)
  have hloc := eventually_charpoly_roots_at_scalar (M j₀) (hM0 j₀) (fun i j => (hMA j₀ i j).continuousAt) hwin
  have hRR : ∀ᶠ t in 𝓝 s, ∀ w, (M j₀ t).charpoly.IsRoot w → conj w = w := by
    filter_upwards [hU,hloc,hadm,hsym] with t htU htM htA hsA
    intro w hw
    have he := hUW (show (t,w) ∈ U ×ˢ W from ⟨htU,(htM w hw).1.1⟩) j₀
    have hwe : End.HasEigenvalue (T j₀ t).toLinearMap w := he.mpr hw
    obtain ⟨b,hb,hbe⟩ := htA
    rw [hreal j₀ t hb hbe] at hwe
    exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (fibreResolvent_isSelfAdjoint _ _ hsA b hb hbe (k j₀))).conj_eigenvalue_eq_self hwe
  let f (p : ℝ × ℝ) : ℝ × ℂ := (p.1,((p.2 : ℂ)+1)⁻¹)
  have hf : ContinuousAt f (s,E) := continuousAt_fst.prodMk
    (((Complex.continuous_ofReal.continuousAt.comp continuousAt_snd).add continuousAt_const).inv₀ he₀)
  have henergy : ∀ᶠ p : ℝ × ℝ in 𝓝 (s,E), -1 < p.2 := continuousAt_snd.tendsto.eventually
    (lt_mem_nhds (show (-1 : ℝ) < E by linarith))
  have hcov : ∀ᶠ p : ℝ × ℝ in 𝓝 (s,E), p ∈ S → ∃ w : ℂ, ∀ j, (M j p.1).charpoly.IsRoot w := by
    filter_upwards [hf.tendsto.eventually hpolys,continuousAt_fst.tendsto.eventually hadm,henergy]
      with p hchar had hpos
    intro hmem
    obtain ⟨b,hb,hbe⟩ := had
    have he : (p.2 : ℂ)+1 ≠ 0 := by exact_mod_cast (show p.2+1 ≠ 0 by linarith)
    refine ⟨_,fun j => (hchar j).mp ?_⟩
    change End.HasEigenvalue (T j p.1).toLinearMap _
    rw [hreal j p.1 hb hbe]
    exact (present_iff_fibreResolvent_eigenvalue _ _ b hb hbe (k j) p.2 he).mp (hS p hmem j)
  have hroot := panel_common_root_of_parameter_accumulation hp j₀ M hMA hRR hcov
  filter_upwards [hroot,hRR,hU,hloc,hadm] with t ht htR htU htM htA
  obtain ⟨w,hw⟩ := ht
  obtain ⟨⟨hwW,hwV⟩,hwne⟩ := htM w (hw j₀)
  obtain ⟨b,hb,hbe⟩ := htA
  have hre : (w.re : ℂ) = w := Complex.conj_eq_iff_re.mp (htR w (hw j₀))
  have hgi : ((g w : ℝ) : ℂ)+1 = w⁻¹ := by
    have h : (((w⁻¹).re : ℝ) : ℂ) = w⁻¹ := by rw [← hre]; simp
    simpa [g] using h
  refine ⟨g w,hwV,fun j => ?_⟩
  apply (present_iff_fibreResolvent_eigenvalue _ _ b hb hbe (k j) (g w) (hgi ▸ inv_ne_zero hwne)).mpr
  rw [hgi,inv_inv,← hreal j t hb hbe]
  exact (hUW (show (t,w) ∈ U ×ˢ W from ⟨htU,hwW⟩) j).mpr (hw j)

/-- Joint-neighborhood version for testing the same energy in a
local stiffness-drift inequality. -/
theorem affine_panel_collision_persists_joint (A B : Field) (hA : BoundedField A)
    (hB : BoundedField B) (k : ι → Phase) (j₀ : ι) {S : Set (ℝ × ℝ)} {s E : ℝ}
    (hp : (s,E) ∈ collisionCondensation S)
    (hS : ∀ p ∈ S, PanelPresent (affineField A B p.1) k p.2)
    (hE : 0 ≤ E) (hadm : ∀ᶠ t in 𝓝 s, ∃ a > 0, RealElliptic (affineField A B t) a)
    (hsym : ∀ᶠ t in 𝓝 s, ∀ x i j, affineField A B t x i j = affineField A B t x j i)
    {P : ℝ × ℝ → Prop} (hP : ∀ᶠ p in 𝓝 (s,E), P p) :
    ∀ᶠ t in 𝓝 s, ∃ e, P (t,e) ∧ PanelPresent (affineField A B t) k e := by
  have hacc : ∃ᶠ p : ℝ × ℝ in 𝓝 (s,E), p ∈ S ∧ p.1 ≠ s := by
    intro h
    obtain ⟨W,hW,ho,hu⟩ := eventually_nhds_iff.mp h
    apply hp W ho hu
    apply (countable_singleton s).mono
    rintro _ ⟨p,⟨hpW,hpS⟩,rfl⟩
    exact not_ne_iff.mp (fun hn => hW p hpW ⟨hpS,hn⟩)
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hP
  filter_upwards [hU,affine_panel_collision_persists_of_accumulation A B hA hB k j₀ hacc hS hE hadm hsym hV]
    with t ht ⟨e,he,hep⟩
  exact ⟨e,hUV (show (t,e) ∈ U ×ˢ V from ⟨ht,he⟩),hep⟩

/-- If the parameters with a shared energy are countable on a surrounding
set, only finitely many can occur in a compact parameter–energy window. -/
theorem affine_panel_collision_finite_on_compact (A B : Field)
    (hA : BoundedField A) (hB : BoundedField B) (k : ι → Phase) (j₀ : ι)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) {J : Set ℝ}
    (hJ : ∀ p ∈ K, J ∈ 𝓝 p.1)
    (hE : ∀ p ∈ K, 0 ≤ p.2)
    (hadm : ∀ t ∈ J, ∃ a > 0, RealElliptic (affineField A B t) a)
    (hsym : ∀ t ∈ J, ∀ x i j, affineField A B t x i j = affineField A B t x j i)
    (hcount : {t ∈ J | ∃ e, PanelPresent (affineField A B t) k e}.Countable) :
    (Prod.fst '' {p ∈ K | PanelPresent (affineField A B p.1) k p.2}).Finite := by
  classical
  let S : Set (ℝ × ℝ) := {p | PanelPresent (affineField A B p.1) k p.2}
  have hloc (p : K) : ∀ᶠ q in 𝓝 p.1, ¬ (q ∈ S ∧ q.1 ≠ p.1.1) := by
    by_contra h
    have hfreq : ∃ᶠ q in 𝓝 p.1, q ∈ S ∧ q.1 ≠ p.1.1 := h
    have he := affine_panel_collision_persists_of_accumulation A B hA hB k j₀ hfreq (fun _ hx => hx)
      (hE _ p.2) (Eventually.mono (hJ _ p.2) hadm) (Eventually.mono (hJ _ p.2) hsym)
      (V := univ) univ_mem
    obtain ⟨b,c,hbc,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp (he.and (hJ _ p.2))
    apply (not_le_of_gt (hbc.1.trans hbc.2))
    apply Cardinal.Real.Ioo_countable_iff.mp (hcount.mono ?_)
    intro t ht
    obtain ⟨⟨e,_,hp⟩,hJt⟩ := hi ht
    exact ⟨hJt,e,hp⟩
  choose U hU ho hu using fun p : K => eventually_nhds_iff.mp (hloc p)
  obtain ⟨W,hW⟩ := hK.elim_finite_subcover U ho (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hu ⟨x,hx⟩⟩)
  apply (W.finite_toSet.image (fun p : K => p.1.1)).subset
  rintro _ ⟨q,⟨hq,hpres⟩,rfl⟩
  obtain ⟨p,hp,hqp⟩ := mem_iUnion₂.mp (hW hq)
  exact ⟨p,hp,not_ne_iff.mp fun hn => hU p q hqp ⟨hpres,Ne.symm hn⟩⟩

end PeriodicAcoustic
