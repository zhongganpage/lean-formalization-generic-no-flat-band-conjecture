import PeriodicAcoustic.ComplexPhysicalPersistence
import PeriodicAcoustic.RealFlatness
import PeriodicAcoustic.LocalZeros
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! A nonflat prescribed energy is absent at Lebesgue-almost every real phase.
Separate coordinate lines and Fubini suffice in dimension three. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace PeriodicAcoustic

/-- Updating one component of an omitting phase leaves at most countably many
exceptional values for that component. -/
theorem countable_present_coordinate_line (A : Field) (hA : BoundedField A)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a) (E : ℝ) (k : Phase) (j : Fin 3)
    (hk : ¬ Present A k E) : {t : ℝ | Present A (Function.update k j t) E}.Countable := by
  let P : Set (Fin 3 → ℂ) := {z | ComplexPresent A hA E z}
  have hP : HasLocalHolomorphicTests P := by
    intro z
    let R := ∑ i, ‖z i‖
    obtain ⟨K, hK⟩ := exists_uniform_isUnit_complexExteriorCompression A hA a ha hell E R
    exact local_holomorphic_det_of_unit_high A hA E z (modeCube K)
      (hK z (fun i => Finset.single_le_sum (fun j _ => norm_nonneg (z j)) (Finset.mem_univ i)) E le_rfl)
  let f (t : ℂ) : Fin 3 → ℂ := Function.update (fun i => (k i : ℂ)) j t
  have hf (t : ℂ) : AnalyticAt ℂ f t := by
    apply AnalyticAt.pi
    intro i
    by_cases hij : i = j
    · subst i
      change AnalyticAt ℂ (fun s : ℂ => Function.update (fun i => (k i : ℂ)) j s j) t
      simp only [Function.update_self]
      exact analyticAt_id
    · simpa only [f, Function.update_of_ne hij] using
        (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (k i : ℂ)) t)
  have hreal (t : ℝ) : f (t : ℂ) = fun i => (Function.update k j t i : ℂ) := by
    funext i
    by_cases hij : i = j <;> simp [f, hij]
  have hm : ((k j : ℝ) : ℂ) ∉ f ⁻¹' P := by
    change ¬ ComplexPresent A hA E (f ((k j : ℝ) : ℂ))
    rw [hreal, complexPresent_real_iff, Function.update_eq_self]
    exact hk
  have hc := (hP.preimage_line f hf).countable_real_trace_of_omitted ⟨_, hm⟩
  apply hc.mono
  intro t ht
  change ComplexPresent A hA E (f (t : ℂ))
  rwa [hreal, complexPresent_real_iff]

private theorem ae_omitted_coordinate_line (A : Field) (hA : BoundedField A)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a) (E : ℝ) (k : Phase) (j : Fin 3)
    (hk : ¬ Present A k E) : ∀ᵐ t ∂(volume : Measure ℝ), ¬ Present A (Function.update k j t) E := by
  rw [ae_iff]
  simpa only [not_not] using (countable_present_coordinate_line A hA a ha hell E k j hk).measure_zero volume

private def phaseOfTriple (p : ℝ × ℝ × ℝ) : Phase := ![p.1, p.2.1, p.2.2]

private theorem phaseOfTriple_continuous : Continuous phaseOfTriple := by
  apply continuous_pi
  intro i
  fin_cases i <;> unfold phaseOfTriple <;> fun_prop

private theorem updated_phase_eq_triple (k : Phase) (x y z : ℝ) :
    Function.update (Function.update (Function.update k 0 x) 1 y) 2 z = phaseOfTriple (x,y,z) := by
  funext i
  fin_cases i <;> simp [phaseOfTriple]

/-- Existence of one omitting phase gives omission at Lebesgue-almost every
phase. This is the measure-theoretic input for the whole-space Floquet step. -/
theorem ae_omitting_phases (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) (E : ℝ) (hmiss : ∃ k, ¬ Present A k E) :
    ∀ᵐ k ∂(volume : Measure Phase), ¬ Present A k E := by
  obtain ⟨k, hk⟩ := hmiss
  let good : Set Phase := {p | ¬ Present A p E}
  have hg : IsOpen good := isOpen_phases_omitting A hA a ha hell E
  have hprod : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ × ℝ)), phaseOfTriple p ∈ good := by
    change ∀ᵐ p ∂(volume : Measure (ℝ × ℝ × ℝ)), p ∈ phaseOfTriple ⁻¹' good
    rw [Measure.volume_eq_prod, Measure.ae_prod_mem_iff_ae_ae_mem
      (hg.preimage phaseOfTriple_continuous).measurableSet]
    filter_upwards [ae_omitted_coordinate_line A hA a ha hell E k 0 hk] with x hx
    have hcont : Continuous (fun p : ℝ × ℝ => phaseOfTriple (x,p)) :=
      phaseOfTriple_continuous.comp (continuous_const.prodMk continuous_id)
    change ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p ∈ (fun z => phaseOfTriple (x,z)) ⁻¹' good
    rw [Measure.volume_eq_prod, Measure.ae_prod_mem_iff_ae_ae_mem (hg.preimage hcont).measurableSet]
    filter_upwards [ae_omitted_coordinate_line A hA a ha hell E (Function.update k 0 x) 1 hx] with y hy
    filter_upwards [ae_omitted_coordinate_line A hA a ha hell E
        (Function.update (Function.update k 0 x) 1 y) 2 hy] with z hz
    change phaseOfTriple (x,y,z) ∈ good
    rwa [← updated_phase_eq_triple k x y z]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  let e' := (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ)
  have he : MeasurePreserving e := volume_preserving_piFinSuccAbove _ 0
  have he' : MeasurePreserving e' := (MeasurePreserving.id _).prod (volume_preserving_finTwoArrow ℝ)
  have hm := (he'.comp he).quasiMeasurePreserving.ae hprod
  filter_upwards [hm] with p hp
  have hp' : phaseOfTriple (e' (e p)) = p := by
    funext i
    fin_cases i <;> rfl
  exact hp' ▸ hp

theorem flat_iff_not_ae_omitted (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) (E : ℝ) :
    Flat A E ↔ ¬ (∀ᵐ k ∂(volume : Measure Phase), ¬ Present A k E) := by
  constructor
  · intro hf h
    have hb : ∀ᶠ _ : Phase in ae volume, False := h.mono fun k hk => hk (hf k)
    exact Filter.eventually_const.mp hb
  · intro h
    by_contra hf
    exact h (ae_omitting_phases A hA a ha hell E (not_forall.mp hf))

/-- Once a decomposed candidate is known to solve the weak fibre equation
almost everywhere, one omitting phase forces the entire section to vanish. -/
theorem ae_zero_of_fibre_kernel_section (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) (E : ℝ) (hmiss : ∃ k, ¬ Present A k E)
    (u : Phase → formGraph 0)
    (hu : ∀ᵐ k ∂(volume : Measure Phase), formPencil A hA E k (u k) = 0) :
    ∀ᵐ k ∂(volume : Measure Phase), u k = 0 := by
  filter_upwards [ae_omitting_phases A hA a ha hell E hmiss, hu] with k hk hz
  by_contra hne
  exact hk ((present_iff_formPencil_kernel A hA E k).mpr ⟨u k, hne, hz⟩)

end PeriodicAcoustic
