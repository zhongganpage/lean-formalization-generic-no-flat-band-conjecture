import PeriodicAcoustic.PotentialFibre
import PeriodicAcoustic.BlochPhaseMeasure

/-! Analytic kernel tests for a bounded periodic potential give
almost-every-phase omission, including on the normalized Bloch torus. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

private theorem countable_real_coordinate_trace_of_omitted
    (P : Set (Fin 3 → ℂ)) (hP : HasLocalHolomorphicTests P) (k : Phase) (j : Fin 3)
    (hk : (fun i => (k i : ℂ)) ∉ P) :
    {t : ℝ | (fun i => (Function.update k j t i : ℂ)) ∈ P}.Countable := by
  let f (t : ℂ) : Fin 3 → ℂ := Function.update (fun i => (k i : ℂ)) j t
  have hf (t : ℂ) : AnalyticAt ℂ f t := by
    apply AnalyticAt.pi
    intro i
    by_cases hij : i = j
    · subst i
      change AnalyticAt ℂ (fun s : ℂ => Function.update (fun i => (k i : ℂ)) j s j) t
      simp only [Function.update_self]
      exact analyticAt_id
    · simpa only [f,Function.update_of_ne hij] using
        (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (k i : ℂ)) t)
  have hfReal (t : ℝ) : f (t : ℂ) = fun i => (Function.update k j t i : ℂ) := by
    funext i
    by_cases hij : i = j <;> simp [f,hij]
  have hm : ((k j : ℝ) : ℂ) ∉ f ⁻¹' P := by
    change f ((k j : ℝ) : ℂ) ∉ P
    rwa [hfReal,Function.update_eq_self]
  exact ((hP.preimage_line f hf).countable_real_trace_of_omitted ⟨_,hm⟩).mono
    (fun t ht => by change f (t : ℂ) ∈ P; rwa [hfReal])

private theorem ae_real_coordinate_omitted (P : Set (Fin 3 → ℂ))
    (hP : HasLocalHolomorphicTests P) (k : Phase) (j : Fin 3)
    (hk : (fun i => (k i : ℂ)) ∉ P) :
    ∀ᵐ t ∂(volume : Measure ℝ), (fun i => (Function.update k j t i : ℂ)) ∉ P := by
  rw [ae_iff]
  simpa only [not_not] using (countable_real_coordinate_trace_of_omitted P hP k j hk).measure_zero volume

private def potentialPhaseOfTriple (p : ℝ × ℝ × ℝ) : Phase := ![p.1,p.2.1,p.2.2]

private theorem potentialPhaseOfTriple_continuous : Continuous potentialPhaseOfTriple := by
  apply continuous_pi
  intro i
  fin_cases i <;> unfold potentialPhaseOfTriple <;> fun_prop

private theorem updated_phase_eq_potentialTriple (k : Phase) (x y z : ℝ) :
    Function.update (Function.update (Function.update k 0 x) 1 y) 2 z = potentialPhaseOfTriple (x,y,z) := by
  funext i
  fin_cases i <;> simp [potentialPhaseOfTriple]

/-- For three real phase coordinates one missed point of a locus with
local holomorphic tests implies omission at almost every real phase. -/
theorem HasLocalHolomorphicTests.ae_real_omitted {P : Set (Fin 3 → ℂ)}
    (hP : HasLocalHolomorphicTests P) (k : Phase) (hk : (fun i => (k i : ℂ)) ∉ P) :
    ∀ᵐ p ∂(volume : Measure Phase), (fun i => (p i : ℂ)) ∉ P := by
  let lift (p : Phase) : Fin 3 → ℂ := fun i => (p i : ℂ)
  let good : Set Phase := {p | lift p ∉ P}
  have hc : Continuous lift :=
    continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
  have hg : IsOpen good := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    obtain ⟨U,hUmem,hUopen,_,f,hfa,hf⟩ := hP (lift p)
    have hnf : f (lift p) ≠ 0 := fun h => hp ((hf _ hUmem).mpr h)
    have hnear := hc.continuousAt.eventually (hUopen.eventually_mem hUmem)
    have hfnear := ((hfa _ hUmem).continuousAt.comp hc.continuousAt).eventually_ne hnf
    filter_upwards [hnear,hfnear] with q hq hneq
    exact fun hp => hneq ((hf _ hq).mp hp)
  have hprod : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ × ℝ)), potentialPhaseOfTriple p ∈ good := by
    change ∀ᵐ p ∂(volume : Measure (ℝ × ℝ × ℝ)), p ∈ potentialPhaseOfTriple ⁻¹' good
    rw [Measure.volume_eq_prod,Measure.ae_prod_mem_iff_ae_ae_mem
      (hg.preimage potentialPhaseOfTriple_continuous).measurableSet]
    filter_upwards [ae_real_coordinate_omitted P hP k 0 hk] with x hx
    have hcont : Continuous (fun p : ℝ × ℝ => potentialPhaseOfTriple (x,p)) :=
      potentialPhaseOfTriple_continuous.comp (continuous_const.prodMk continuous_id)
    change ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p ∈ (fun z => potentialPhaseOfTriple (x,z)) ⁻¹' good
    rw [Measure.volume_eq_prod,Measure.ae_prod_mem_iff_ae_ae_mem (hg.preimage hcont).measurableSet]
    filter_upwards [ae_real_coordinate_omitted P hP (Function.update k 0 x) 1 hx] with y hy
    filter_upwards [ae_real_coordinate_omitted P hP (Function.update (Function.update k 0 x) 1 y) 2 hy]
      with z hz
    change potentialPhaseOfTriple (x,y,z) ∈ good
    rwa [← updated_phase_eq_potentialTriple k x y z]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  let e' := (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ)
  have he : MeasurePreserving e := volume_preserving_piFinSuccAbove _ 0
  have he' : MeasurePreserving e' := (MeasurePreserving.id _).prod (volume_preserving_finTwoArrow ℝ)
  have hm := (he'.comp he).quasiMeasurePreserving.ae hprod
  filter_upwards [hm] with p hp
  have hp' : potentialPhaseOfTriple (e' (e p)) = p := by
    funext i
    fin_cases i <;> rfl
  exact hp' ▸ hp

theorem ae_blochPhaseLift_omitted_withPotential
    (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (W : CellL2 →L[ℂ] CellL2) (E : ℝ)
    (hmiss : ∃ k, ¬ PresentWithPotential A W k E) :
    ∀ᵐ q : Cell ∂volume, ¬ PresentWithPotential A W (blochPhaseLift q) E := by
  obtain ⟨k,hk⟩ := hmiss
  have hP := potential_kernel_locus_hasLocalHolomorphicTests A hA a ha hell E W
  have hn : (fun i => (k i : ℂ)) ∉ {z : Fin 3 → ℂ |
      ∃ u : formGraph 0, u ≠ 0 ∧ complexPencilWithPotential A hA E W z u = 0} :=
    fun h => hk ((presentWithPotential_iff_real_pencil A hA W E k).mpr h)
  have hae := blochPhaseLift_quasiMeasurePreserving.ae (hP.ae_real_omitted k hn)
  refine hae.mono fun q hq => ?_
  exact fun h => hq ((presentWithPotential_iff_real_pencil A hA W E (blochPhaseLift q)).mp h)

end PeriodicAcoustic
