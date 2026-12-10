import PeriodicAcoustic.PhysicalResolventClearance

/-! Transfer of compact-window fibre omission under convergence of the
physical negative-energy resolvents. -/

noncomputable section

open Filter Set Module
open scoped Topology

namespace PeriodicAcoustic.Class42

set_option maxHeartbeats 800000 in
/-- A compact energy window admits a common finite panel of omitting
phases for the approximating fields. Convergence in operator norm is
needed at each fixed real phase, so uniform convergence in phase is
more than sufficient. -/
theorem exists_finite_omitting_panel_of_fibreResolvent_tendsto
    {ι : Type*} (l : Filter ι)
    (A₀ : Field) (hA₀ : BoundedField A₀)
    (A : ι → Field) (hA : ∀ i, BoundedField (A i))
    {a₀ a : ℝ} (ha₀ : 0 < a₀) (ha : 0 < a)
    (hell₀ : RealElliptic A₀ a₀) (hell : ∀ i, RealElliptic (A i) a)
    (I : Set ℝ) (hI : IsCompact I) (hI₀ : I ⊆ Ici 0) (hbase : NoFlatOn A₀ I)
    (hconv : ∀ k, Tendsto (fun i => fibreResolvent (A i) (hA i) a ha (hell i) k)
      l (𝓝 (fibreResolvent A₀ hA₀ a₀ ha₀ hell₀ k))) :
    ∃ F : Finset Phase, ∀ᶠ i in l, ∀ E ∈ I, ∃ k ∈ F, ¬ Present (A i) k E := by
  classical
  let O := CellL2 →L[ℂ] CellL2
  let ν (E : ℝ) : ℂ := ((E : ℂ)+1)⁻¹
  let R₀ (k : Phase) := fibreResolvent A₀ hA₀ a₀ ha₀ hell₀ k
  let R (k : Phase) (i : ι) := fibreResolvent (A i) (hA i) a ha (hell i) k
  have hden (E : ℝ) (hE : E ∈ I) : (E : ℂ)+1 ≠ 0 := by
    have hpos : 0 ≤ E := hI₀ hE
    exact_mod_cast (show E+1 ≠ 0 by linarith)
  have hlocal (E : I) : ∃ (k : Phase) (U : Set ℝ), IsOpen U ∧ E.val ∈ U ∧
      ∀ᶠ i in l, ∀ e ∈ U, e ∈ I → ¬ Present (A i) k e := by
    obtain ⟨k,hk⟩ := hbase E E.property
    have hE := hden E E.property
    have heq := present_iff_fibreResolvent_eigenvalue A₀ hA₀ a₀ ha₀ hell₀ k E hE
    have hC := compactOperator_hasEigenvalue_iff_not_isUnit
      (isCompactOperator_fibreResolvent A₀ hA₀ a₀ ha₀ hell₀ k) (inv_ne_zero hE)
    have hUnit : IsUnit (ν E • (1 : O)-R₀ k) :=
      not_not.mp (fun hn => hk (heq.mpr (hC.mpr hn)))
    let P (p : ι × ℝ) := ν p.2 • (1 : O)-R k p.1
    have hν : ContinuousAt ν E.val :=
      ((Complex.continuous_ofReal.continuousAt).add continuousAt_const).inv₀ hE
    have hν' : Tendsto (ν ∘ Prod.snd) (l ×ˢ 𝓝 E.val) (𝓝 (ν E)) :=
      hν.tendsto.comp tendsto_snd
    have hR : Tendsto (R k ∘ Prod.fst) (l ×ˢ 𝓝 E.val) (𝓝 (R₀ k)) :=
      (hconv k).comp tendsto_fst
    have hP : Tendsto P (l ×ˢ 𝓝 E.val) (𝓝 (ν E • (1 : O)-R₀ k)) :=
      (hν'.smul tendsto_const_nhds).sub hR
    have hnear : {p : ι × ℝ | IsUnit (P p)} ∈ l ×ˢ 𝓝 E.val :=
      hP.eventually ((Units.isOpen (R := O)).mem_nhds hUnit)
    obtain ⟨V,hV,W,hW,hVW⟩ := Filter.mem_prod_iff.mp hnear
    obtain ⟨U,hUW,hU,hEU⟩ := mem_nhds_iff.mp hW
    refine ⟨k,U,hU,hEU,?_⟩
    filter_upwards [show ∀ᶠ i in l, i ∈ V from hV] with i hi
    intro e he heI hp
    have hmem : (i,e) ∈ {p : ι × ℝ | IsUnit (P p)} :=
      hVW (show (i,e) ∈ V ×ˢ W from ⟨hi,hUW he⟩)
    have hUnit' : IsUnit (ν e • (1 : O)-R k i) := by
      change IsUnit (P (i,e)) at hmem
      exact hmem
    have heq' := present_iff_fibreResolvent_eigenvalue (A i) (hA i) a ha (hell i) k e (hden e heI)
    have hC' := compactOperator_hasEigenvalue_iff_not_isUnit
      (isCompactOperator_fibreResolvent (A i) (hA i) a ha (hell i) k)
      (inv_ne_zero (hden e heI))
    have hbad : ¬ IsUnit (ν e • (1 : O)-R k i) := hC'.mp (heq'.mp hp)
    exact hbad hUnit'
  choose k U hU hEU hN using hlocal
  have hcover : I ⊆ ⋃ E : I, U E :=
    fun E hE => mem_iUnion.mpr ⟨⟨E,hE⟩,hEU ⟨E,hE⟩⟩
  obtain ⟨T,hT⟩ := hI.elim_finite_subcover U hU hcover
  refine ⟨T.image k,?_⟩
  filter_upwards [(eventually_all_finset T).mpr (fun E _ => hN E)] with i hi
  intro E hE
  obtain ⟨e,he,heU⟩ := mem_iUnion₂.mp (hT hE)
  exact ⟨k e,Finset.mem_image.mpr ⟨e,he,rfl⟩,hi e he E heU hE⟩

end PeriodicAcoustic.Class42

