import PeriodicAcoustic.InertiaBracket
import PeriodicAcoustic.FourierCompactness
import PeriodicAcoustic.RealFlatness
import Mathlib.Topology.Baire.Lemmas

/-! A real weak fibre has finitely many distinct energies below each bound.
This uses compactness of the form embedding and orthogonality of weak
eigenvectors. -/

noncomputable section

open MeasureTheory UnitAddTorus Metric Set
open scoped ComplexConjugate InnerProductSpace Topology

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

theorem inner_zero_of_distinct_weak_energies {A : Field}
    (hs : ∀ x i j, A x i j = A x j i) {k : Phase} {E F : ℝ} (hEF : E ≠ F)
    (u v : FormVector k) (hu : ∀ w, weakForm A w u = (E : ℂ) * inner ℂ w.val u.val)
    (hv : ∀ w, weakForm A w v = (F : ℂ) * inner ℂ w.val v.val) :
    inner ℂ u.val v.val = 0 := by
  have h := Inertia.weakForm_conjugate hs u v
  rw [hu v, hv u, map_mul, Complex.conj_ofReal, inner_conj_symm] at h
  exact (mul_eq_zero.mp (show ((E : ℂ) - (F : ℂ)) * inner ℂ u.val v.val = 0 by
    rw [sub_mul, h, sub_self])).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hEF))

theorem formGraph_kinetic_norm (k : Phase) (g : formGraph k) :
    ‖g‖^2 = ‖formGraphValue k g‖^2 + kinetic k (mFourierCoeff (formGraphValue k g)) := by
  let u := formGraphEquiv k g
  have h := (gradient_parseval k u.val u.grad u.grad_coeff).tsum_eq
  simp_rw [← mass_fourierCoeff, mass_eq_norm] at h
  change kinetic k (mFourierCoeff u.val) = ∑ i, ‖u.grad i‖ ^ 2 at h
  rw [formGraph_norm_sq]
  change _ + (∑ i, ‖u.grad i‖ ^ 2) = _ + kinetic k (mFourierCoeff u.val)
  rw [h]
  rfl

private theorem shifted_norm_kinetic_bound (k : Phase) (g : formGraph k) :
    kinetic 0 (mFourierCoeff (formGraphValue k g)) ≤
      ‖(formGraphShift k 0).toContinuousLinearMap‖ ^ 2 * ‖g‖ ^ 2 := by
  let s := (formGraphShift k 0).toContinuousLinearMap
  have hv : formGraphValue 0 (s g) = formGraphValue k g := formGraphValue_shift k 0 g
  have hk := formGraph_kinetic_norm 0 (s g)
  rw [hv] at hk
  calc
    _ ≤ ‖s g‖ ^ 2 := by rw [hk]; exact le_add_of_nonneg_left (sq_nonneg _)
    _ ≤ _ := by rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (s.le_opNorm g) _

/-- For one fixed real phase, only finitely many distinct weak eigenvalues
can lie below a prescribed real bound. -/
theorem finite_bounded_weak_energies (A : Field) (hA : BoundedField A)
    (hs : ∀ x i j, A x i j = A x j i) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (k : Phase) (H : ℝ) : {E : ℝ | E ≤ H ∧ Present A k E}.Finite := by
  classical
  let P := {E : ℝ // E ≤ H ∧ Present A k E}
  change Set.Finite {E : ℝ | E ≤ H ∧ Present A k E}
  have hpre (e : P) := e.2.2
  choose u hnonzero heig using hpre
  let g (e : P) := (formGraphEquiv k).symm (u e)
  let c (e : P) : ℂ := (‖(u e).val‖ : ℂ)⁻¹
  let N (e : P) := c e • g e
  let v (e : P) := formGraphValue k (N e)
  have hg (e : P) : formGraphValue k (g e) = (u e).val := by
    change (formGraphEquiv k (g e)).val = (u e).val
    simp only [g, Equiv.apply_symm_apply]
  have hn (e : P) : 0 < ‖(u e).val‖ := norm_pos_iff.mpr (hnonzero e)
  have hc (e : P) : ‖c e‖ = ‖(u e).val‖⁻¹ := by
    simp only [c, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  have hv (e : P) : v e = c e • (u e).val := by
    simp only [v, N, map_smul, hg e]
  have hunit (e : P) : ‖v e‖ = 1 := by
    rw [hv, norm_smul, hc, inv_mul_cancel₀ (hn e).ne']
  let K := 1 + max H 0 / a
  have hN (e : P) : ‖N e‖ ^ 2 ≤ K := by
    have henergy := weak_solution_energy_bound hA hell (u e) (heig e)
    rw [mass_eq_norm] at henergy
    have hkin : kinetic k (mFourierCoeff (u e).val) ≤ (max H 0 / a) * ‖(u e).val‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ha, mul_comm (kinetic k _) a]
      exact henergy.trans (mul_le_mul_of_nonneg_right (e.2.1.trans (le_max_left H 0)) (sq_nonneg _))
    have hgraph := formGraph_kinetic_norm k (g e)
    rw [hg] at hgraph
    change ‖c e • g e‖ ^ 2 ≤ K
    rw [norm_smul, mul_pow, hc, hgraph]
    calc
      _ ≤ ‖(u e).val‖⁻¹ ^ 2 * (‖(u e).val‖ ^ 2 + (max H 0 / a) * ‖(u e).val‖ ^ 2) := by gcongr
      _ = K := by dsimp only [K]; field_simp [(hn e).ne']
  let B := ‖(formGraphShift k 0).toContinuousLinearMap‖ ^ 2 * K
  have hm (e : P) : v e ∈ periodicEnergyBall 1 B := by
    have ht := shifted_norm_kinetic_bound k (N e)
    let w := formGraphEquiv 0 (formGraphShift k 0 (N e))
    have hw : w.val = v e := formGraphValue_shift k 0 (N e)
    have hsum := (gradient_parseval 0 w.val w.grad w.grad_coeff).summable
    rw [hw] at hsum
    refine (mem_periodicEnergyBall_iff 1 B _).mpr ⟨?_, hsum, ?_⟩
    · rw [mass_eq_norm, hunit, one_pow]
    · exact ht.trans (mul_le_mul_of_nonneg_left (hN e) (sq_nonneg _))
  have hsep (e f : P) (hef : e ≠ f) : 1 ≤ dist (v e) (v f) := by
    have hab : (e : ℝ) ≠ (f : ℝ) := fun h => hef (Subtype.ext h)
    have horth := inner_zero_of_distinct_weak_energies hs hab (u e) (u f) (heig e) (heig f)
    have hd : (dist (v e) (v f)) ^ 2 = 2 := by
      rw [dist_eq_norm, norm_sub_sq (𝕜 := ℂ), hunit, hunit, hv, hv, inner_smul_left, inner_smul_right,
        horth]
      norm_num
    apply (sq_le_sq₀ zero_le_one dist_nonneg).mp
    rw [hd]
    norm_num
  obtain ⟨T, hT, hnet⟩ := Metric.totallyBounded_iff.mp (totallyBounded_periodicEnergyBall 1 B)
    (1/2) (by norm_num)
  have hcover (e : P) : ∃ z : T, dist (v e) (z : CellL2) < 1/2 := by
    have h := hnet (hm e)
    simp only [mem_iUnion, mem_ball] at h
    obtain ⟨z, hz, hd⟩ := h
    exact ⟨⟨z, hz⟩, hd⟩
  choose z hz using hcover
  have hz_inj : Function.Injective z := by
    intro e f h
    by_contra hne
    have he := hz e
    rw [h] at he
    have hd := dist_triangle (v e) (z f : CellL2) (v f)
    rw [dist_comm (z f : CellL2) (v f)] at hd
    linarith only [hsep e f hne, he, hz f, hd]
  have : Finite T := hT.to_subtype
  have hfin : Finite P := Finite.of_injective z hz_inj
  exact Set.finite_coe_iff.mp hfin

theorem finite_bounded_flat_energies (A : Field) (hA : BoundedField A)
    (hs : ∀ x i j, A x i j = A x j i) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (H : ℝ) : {E : ℝ | E ≤ H ∧ Flat A E}.Finite :=
  (finite_bounded_weak_energies A hA hs a ha hell 0 H).subset fun _ h => ⟨h.1, h.2 0⟩

theorem countable_weak_energies (A : Field) (hA : BoundedField A)
    (hs : ∀ x i j, A x i j = A x j i) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (k : Phase) : {E : ℝ | Present A k E}.Countable := by
  have hc : (⋃ N : ℕ, {E : ℝ | E ≤ (N : ℝ) ∧ Present A k E}).Countable :=
    Set.countable_iUnion fun N => (finite_bounded_weak_energies A hA hs a ha hell k N).countable
  apply hc.mono
  intro E hE
  obtain ⟨N, hN⟩ := exists_nat_gt E
  exact mem_iUnion.mpr ⟨N, hN.le, hE⟩

/-- At a fixed phase, both an omitting energy and its immediate neighborhood
miss the weak fibre spectrum. -/
theorem isOpen_omitting_energies (A : Field) (hA : BoundedField A)
    (hs : ∀ x i j, A x i j = A x j i) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (k : Phase) : IsOpen {E : ℝ | ¬ Present A k E} := by
  rw [isOpen_iff_mem_nhds]
  intro E hE
  let S := {t : ℝ | t ≤ E + 1 ∧ Present A k t}
  have hc : IsClosed S := (finite_bounded_weak_energies A hA hs a ha hell k (E + 1)).isClosed
  have heM : E ∈ Iio (E + 1) ∩ Sᶜ := ⟨by simp, fun h => hE h.2⟩
  have hM := (isOpen_Iio.inter hc.isOpen_compl).mem_nhds heM
  refine Filter.mem_of_superset hM fun t ht h => ht.2 ?_
  exact ⟨(mem_Iio.mp ht.1).le, h⟩

/-- Once one real phase has been fixed, a dense set of second phases detects
exactly the flat energies by intersecting the two weak fibre spectra. -/
theorem dense_phases_detect_flat_with (A : Field) (hA : BoundedField A)
    (hs : ∀ x i j, A x i j = A x j i) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (k₀ : Phase) : Dense {k : Phase | ∀ E, (Present A k₀ E ∧ Present A k E) ↔ Flat A E} := by
  classical
  let S := {E : ℝ | Present A k₀ E ∧ ¬ Flat A E}
  have hc : S.Countable := (countable_weak_energies A hA hs a ha hell k₀).mono fun _ h => h.1
  have hd : Dense (⋂ E ∈ S, {k : Phase | ¬ Present A k E}) :=
    dense_biInter_of_isOpen (fun E _ => isOpen_phases_omitting A hA a ha hell E) hc
      (fun E h => dense_phases_omitting A hA a ha hell E (not_forall.mp h.2))
  apply hd.mono
  intro k hk E
  constructor
  · intro h
    by_contra hflat
    have hk' := mem_iInter₂.mp hk E ⟨h.1, hflat⟩
    exact hk' h.2
  · intro h
    exact ⟨h k₀, h k⟩

theorem noFlatOn_iff_two_phase_comparison (A : Field) (hA : BoundedField A)
    (hs : ∀ x i j, A x i j = A x j i) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (I : Set ℝ) (k₀ : Phase) (U : Set Phase) (hU : IsOpen U) (hne : U.Nonempty) :
    NoFlatOn A I ↔ ∃ k ∈ U, ∀ E ∈ I, ¬ (Present A k₀ E ∧ Present A k E) := by
  rw [noFlatOn_iff_not_flat]
  constructor
  · intro h
    obtain ⟨k, hk, hk'⟩ := dense_iff_inter_open.mp (dense_phases_detect_flat_with A hA hs a ha hell k₀)
      U hU hne
    exact ⟨k, hk, fun E hE hp => h E hE ((hk' E).mp hp)⟩
  · rintro ⟨k, _, hk⟩ E hE hflat
    exact hk E hE ⟨hflat k₀, hflat k⟩

end PeriodicAcoustic
