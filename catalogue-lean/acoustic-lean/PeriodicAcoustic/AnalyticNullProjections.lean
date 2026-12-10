import PeriodicAcoustic.AnalyticImplicitCluster
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Compactness.Lindelof

/-! Null phase projections of spectral relations. Coordinates are (energy, phase).
The derivative stratification permits arbitrary finite orders of contact. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace PeriodicAcoustic

/-- Phases incident to the prescribed energies in a planar relation. -/
def incidentPhases (S : Set (ℝ × ℝ)) (N : Set ℝ) : Set ℝ :=
  {t | ∃ E ∈ N, (E,t) ∈ S}

theorem null_incidentPhases_of_local (S : Set (ℝ × ℝ)) (N : Set ℝ)
    (h : ∀ x ∈ S, ∃ U ∈ 𝓝 x, volume (incidentPhases (S ∩ U) N) = 0) :
    volume (incidentPhases S N) = 0 := by
  choose U hU hnull using h
  obtain ⟨C,hC,hcov⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_nhds_subcover' U hU
  apply measure_mono_null (t := ⋃ x ∈ C, incidentPhases (S ∩ U x x.2) N) _
    ((measure_biUnion_null_iff hC).mpr (fun x _ => hnull x x.2))
  rintro t ⟨E,hE,hp⟩
  obtain ⟨x, hx, hU'⟩ := mem_iUnion₂.mp (hcov hp)
  exact mem_iUnion₂.mpr ⟨x,hx,E,hE,hp,hU'⟩

/-- Local differentiable graphs send a null energy set to a null set of
incident phases. No measurability assumption on the spectral relation is needed. -/
theorem null_incidentPhases_of_local_graphs (S : Set (ℝ × ℝ)) (N : Set ℝ) (hN : volume N = 0)
    (h : ∀ p ∈ S, ∃ g : ℝ → ℝ, (∀ᶠ E in 𝓝 p.1, DifferentiableAt ℝ g E) ∧
      ∀ᶠ q in 𝓝 p, q ∈ S → q.2 = g q.1) : volume (incidentPhases S N) = 0 := by
  apply null_incidentPhases_of_local
  intro p hp
  obtain ⟨g,hg,hg'⟩ := h p hp
  let U : Set (ℝ × ℝ) := {q | DifferentiableAt ℝ g q.1 ∧ (q ∈ S → q.2 = g q.1)}
  have hU : U ∈ 𝓝 p := (continuousAt_fst.tendsto.eventually hg).and hg'
  let T := N ∩ {E | DifferentiableAt ℝ g E}
  have ht : volume T = 0 := measure_mono_null inter_subset_left hN
  refine ⟨U,hU,measure_mono_null (t := g '' T) ?_
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (fun x hx => hx.2.differentiableWithinAt) ht)⟩
  rintro t ⟨E,hE,hS,hmem⟩
  exact ⟨E,⟨hE,hmem.1⟩,(hmem.2 hS).symm⟩

/-- Finite-order derivatives along the phase, allowing the energy to move. -/
def phaseJet {X : Type*} (D : X × ℝ → ℝ) (m : ℕ) (p : X × ℝ) : ℝ :=
  iteratedDeriv m (fun t => D (p.1,t)) p.2

theorem analyticAt_phaseJet {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D : X × ℝ → ℝ) (m : ℕ) {p : X × ℝ} (h : AnalyticAt ℝ D p) :
    AnalyticAt ℝ (phaseJet D m) p := by
  induction m generalizing p with
  | zero =>
    have he : phaseJet D 0 = D := by funext q; simp [phaseJet]
    rwa [he]
  | succ m ih =>
    let ev := ContinuousLinearMap.apply ℝ ℝ ((0,1) : X × ℝ)
    have ha : AnalyticAt ℝ (fun q => ev (fderiv ℝ (phaseJet D m) q)) p :=
      (ev.analyticAt _).comp (ih h).fderiv
    apply ha.congr
    filter_upwards [h.eventually_analyticAt] with q hq
    have hslice : HasDerivAt (fun t : ℝ => (q.1,t)) (0,1) q.2 :=
      (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
    have hj := (ih hq).differentiableAt.hasFDerivAt.comp_hasDerivAt q.2 hslice
    change _ = iteratedDeriv (m+1) (fun t => D (q.1,t)) q.2
    rw [iteratedDeriv_succ]
    exact hj.deriv.symm

/-- A finite-order zero is handled on its order stratum by differentiating
until the scalar implicit function theorem applies. -/
theorem null_incidentPhases_of_finite_analytic_order (S : Set (ℝ × ℝ)) (D : ℝ × ℝ → ℝ)
    (hD : ∀ p ∈ S, AnalyticAt ℝ D p) (hz : ∀ p ∈ S, D p = 0)
    (hfin : ∀ p ∈ S, ∃ m, phaseJet D m p ≠ 0) (N : Set ℝ) (hN : volume N = 0) :
    volume (incidentPhases S N) = 0 := by
  classical
  let Z (m : ℕ) : Set (ℝ × ℝ) := {p | p ∈ S ∧ phaseJet D m p = 0 ∧ phaseJet D (m+1) p ≠ 0}
  have hcover : S ⊆ ⋃ m, Z m := by
    intro p hp
    let m := Nat.find (hfin p hp)
    have hm : phaseJet D m p ≠ 0 := Nat.find_spec (hfin p hp)
    cases he : m with
    | zero => rw [he] at hm; exact (hm (by simpa [phaseJet] using hz p hp)).elim
    | succ l =>
      have hlt : l < Nat.find (hfin p hp) := by change l < m; omega
      exact mem_iUnion.mpr ⟨l,hp,not_not.mp (Nat.find_min _ hlt),he ▸ hm⟩
  have hn (m : ℕ) : volume (incidentPhases (Z m) N) = 0 := by
    apply null_incidentPhases_of_local_graphs _ _ hN
    rintro p ⟨hp,hzero,hne⟩
    have hJ := analyticAt_phaseJet D m (hD p hp)
    let f (t : ℝ) := phaseJet D m (p.1,t)
    have hf : AnalyticAt ℝ f p.2 := hJ.comp (f := fun t : ℝ => (p.1,t)) (analyticAt_const.prod analyticAt_id)
    have hd : deriv f p.2 ≠ 0 := by simpa only [f,phaseJet,iteratedDeriv_succ] using hne
    obtain ⟨g,_,hg,_,hg'⟩ := exists_analytic_implicit_of_slice (phaseJet D m) p.1 p.2 hJ
      _ (hf.differentiableAt.hasDerivAt.hasFDerivAt_equiv hd)
    refine ⟨g,hg.eventually_analyticAt.mono fun E hE => hE.differentiableAt,?_⟩
    filter_upwards [hg'] with q hq
    intro hq'
    exact hq (hq'.2.1.trans hzero.symm)
  apply measure_mono_null (t := ⋃ m, incidentPhases (Z m) N) _ ((measure_iUnion_null_iff).mpr hn)
  rintro t ⟨E,hE,hp⟩
  obtain ⟨m,hm⟩ := mem_iUnion.mp (hcover hp)
  exact mem_iUnion.mpr ⟨m,E,hE,hm⟩

/-- For an analytic slice it suffices that the fixed-energy determinant
does not vanish identically in any phase neighborhood of the zero. -/
theorem null_incidentPhases_of_nontrivial_analytic_slices (S : Set (ℝ × ℝ)) (D : ℝ × ℝ → ℝ)
    (hD : ∀ p ∈ S, AnalyticAt ℝ D p) (hz : ∀ p ∈ S, D p = 0)
    (hn : ∀ p ∈ S, ¬ ∀ᶠ t in 𝓝 p.2, D (p.1,t) = 0) (N : Set ℝ) (hN : volume N = 0) :
    volume (incidentPhases S N) = 0 := by
  apply null_incidentPhases_of_finite_analytic_order S D hD hz _ N hN
  intro p hp
  let f (t : ℝ) := D (p.1,t)
  have ha : AnalyticAt ℝ f p.2 :=
    (hD p hp).comp (f := fun t : ℝ => (p.1,t)) (analyticAt_const.prod analyticAt_id)
  have hfinite : analyticOrderAt f p.2 ≠ ⊤ := fun h => hn p hp (analyticOrderAt_eq_top.mp h)
  exact ⟨analyticOrderNatAt f p.2,(analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero ha
    |>.mp (Nat.cast_analyticOrderNatAt hfinite).symm).2⟩

/-- Complex determinants need no component choice. Their squared modulus is
a real analytic scalar with exactly the same zeros and zero germs. -/
theorem null_incidentPhases_of_complex_analytic_slices (S : Set (ℝ × ℝ)) (D : ℝ × ℝ → ℂ)
    (hD : ∀ p ∈ S, AnalyticAt ℝ D p) (hz : ∀ p ∈ S, D p = 0)
    (hn : ∀ p ∈ S, ¬ ∀ᶠ t in 𝓝 p.2, D (p.1,t) = 0) (N : Set ℝ) (hN : volume N = 0) :
    volume (incidentPhases S N) = 0 := by
  let F (p : ℝ × ℝ) := Complex.normSq (D p)
  apply null_incidentPhases_of_nontrivial_analytic_slices S F _ _ _ N hN
  · intro p hp
    have hr := (Complex.reCLM.analyticAt _).comp (hD p hp)
    have hi := (Complex.imCLM.analyticAt _).comp (hD p hp)
    exact (hr.mul hr).add (hi.mul hi)
  · intro p hp
    exact Complex.normSq_eq_zero.mpr (hz p hp)
  · intro p hp h
    exact hn p hp (h.mono fun _ ht => Complex.normSq_eq_zero.mp ht)

/-- A separate determinant can be used in each chart. The phase germ
condition is imposed along the part of the relation contained in that chart. -/
theorem null_incidentPhases_of_local_analytic_determinants (S : Set (ℝ × ℝ))
    (h : ∀ p ∈ S, ∃ U ∈ 𝓝 p, ∃ D : ℝ × ℝ → ℂ, ∀ q ∈ S ∩ U,
      AnalyticAt ℝ D q ∧ D q = 0 ∧ ¬ ∀ᶠ t in 𝓝 q.2, D (q.1,t) = 0)
    (N : Set ℝ) (hN : volume N = 0) : volume (incidentPhases S N) = 0 := by
  apply null_incidentPhases_of_local
  intro p hp
  obtain ⟨U,hU,D,hd⟩ := h p hp
  exact ⟨U,hU,null_incidentPhases_of_complex_analytic_slices _ D
    (fun q hq => (hd q hq).1) (fun q hq => (hd q hq).2.1) (fun q hq => (hd q hq).2.2) N hN⟩

end PeriodicAcoustic
