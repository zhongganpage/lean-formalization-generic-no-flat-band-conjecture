import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Connected.Clopen
import PeriodicAcoustic.WeakFibre

/-! A local analytic scalar test transports persistence of a fibre energy.
The construction of such local tests is a separate spectral step. -/

open Set
open scoped BigOperators
open scoped Topology

namespace PeriodicAcoustic

/-- If membership is locally the vanishing of an analytic function on
connected open neighborhoods, nonempty interior forces global membership. -/
theorem analytic_zero_locus_of_nonempty_interior
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [PreconnectedSpace V]
    (P : Set V)
    (hlocal : ∀ x : V, ∃ U : Set V, x ∈ U ∧ IsOpen U ∧ IsPreconnected U ∧
      ∃ f : V → ℂ, AnalyticOnNhd ℝ f U ∧ ∀ y ∈ U, (y ∈ P ↔ f y = 0))
    (hP : (interior P).Nonempty) : P = univ := by
  have hclosed : IsClosed (interior P) := by
    apply isClosed_of_closure_subset
    intro x hx
    obtain ⟨U, hxU, hU, hconn, f, hf, htest⟩ := hlocal x
    obtain ⟨y, hyU, hyP⟩ := mem_closure_iff_nhds.mp hx U (hU.mem_nhds hxU)
    have hevent : f =ᶠ[𝓝 y] 0 := by
      filter_upwards [hU.eventually_mem hyU, isOpen_interior.eventually_mem hyP] with z hzU hzP
      exact (htest z hzU).mp (interior_subset hzP)
    have hall := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hyU hevent
    have hUP : U ⊆ P := fun z hz => (htest z hz).mpr (hall hz)
    exact interior_maximal hUP hU hxU
  have hfull : interior P = univ := IsClopen.eq_univ ⟨hclosed, isOpen_interior⟩ hP
  exact eq_univ_of_univ_subset (hfull ▸ interior_subset)

/-- The real open-set definition of a flat energy follows from local
analytic tests for the physical weak fibre. -/
theorem flat_iff_open_persistence_of_local_analytic_tests (A : Field) (E : ℝ)
    (hlocal : ∀ x : Phase, ∃ U : Set Phase, x ∈ U ∧ IsOpen U ∧ IsPreconnected U ∧
      ∃ f : Phase → ℂ, AnalyticOnNhd ℝ f U ∧ ∀ y ∈ U, (Present A y E ↔ f y = 0)) :
    Flat A E ↔ ∃ U : Set Phase, IsOpen U ∧ U.Nonempty ∧ ∀ y ∈ U, Present A y E := by
  constructor
  · intro h
    exact ⟨univ, isOpen_univ, univ_nonempty, fun y _ => h y⟩
  · rintro ⟨U, hU, hnon, hkernel⟩
    let P : Set Phase := {k | Present A k E}
    have hP : (interior P).Nonempty :=
      hnon.mono (interior_maximal hkernel hU)
    have hall := analytic_zero_locus_of_nonempty_interior P hlocal hP
    intro k
    exact (show k ∈ P by rw [hall]; exact mem_univ k)

/-- A finite determinant depends analytically on the phase when each of its
matrix entries does. The matrix size may be chosen separately on each chart. -/
theorem analyticOnNhd_det {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype ι] [DecidableEq ι] {U : Set V} (M : V → Matrix ι ι ℂ)
    (hM : ∀ i j, AnalyticOnNhd ℝ (fun x => M x i j) U) :
    AnalyticOnNhd ℝ (fun x => (M x).det) U := by
  intro x hx
  simp only [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  exact analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ (fun i _ => hM (σ i) i x hx))

/-- Entrywise analytic finite matrices suffice for the continuation step.
This is the form used for a local Schur complement. -/
theorem flat_iff_open_persistence_of_local_schur_tests (A : Field) (E : ℝ)
    (hlocal : ∀ x : Phase, ∃ U : Set Phase, x ∈ U ∧ IsOpen U ∧ IsPreconnected U ∧
      ∃ (d : ℕ) (M : Phase → Matrix (Fin d) (Fin d) ℂ),
        (∀ i j, AnalyticOnNhd ℝ (fun k => M k i j) U) ∧
        ∀ k ∈ U, (Present A k E ↔ (M k).det = 0)) :
    Flat A E ↔ ∃ U : Set Phase, IsOpen U ∧ U.Nonempty ∧ ∀ y ∈ U, Present A y E := by
  apply flat_iff_open_persistence_of_local_analytic_tests
  intro x
  obtain ⟨U, hx, hU, hcon, _, M, ha, htest⟩ := hlocal x
  exact ⟨U, hx, hU, hcon, fun k => (M k).det, analyticOnNhd_det M ha, htest⟩

end PeriodicAcoustic
