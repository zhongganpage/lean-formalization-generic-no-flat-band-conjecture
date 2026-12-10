import PeriodicAcoustic.RationalSchurIntervalCompleteness
import PeriodicAcoustic.ComplexPencilInvertibility

/-! An omitted complex phase can be approximated by certificate phases.
The interval checks guarantee omission at the phase they specify. -/

open Set
open scoped BigOperators Topology

namespace PeriodicAcoustic

theorem isOpen_complexFibreOmission (A : Field) (hA : BoundedField A) {a : ℝ} (ha : 0 < a)
    (hell : RealElliptic A a) (E : ℝ) : IsOpen {z : ComplexPhase | ¬ ComplexPresent A hA E z} := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  let R := ∑ i, ‖z i‖
  obtain ⟨K,hK⟩ := exists_uniform_isUnit_complexExteriorCompression A hA a ha hell E R
  have hzi (i : Fin 3) : ‖z i‖ ≤ R := Finset.single_le_sum (fun j _ => norm_nonneg (z j)) (Finset.mem_univ i)
  obtain ⟨U,hzU,hU,_,f,hf,hdet⟩ := local_holomorphic_det_of_unit_high A hA E z (modeCube K)
    (hK z hzi E le_rfl)
  have hfn : f z ≠ 0 := fun he => hz ((hdet z hzU).mpr he)
  have hopen : IsOpen (U ∩ f ⁻¹' ({0} : Set ℂ)ᶜ) :=
    hf.continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton
  apply Filter.mem_of_superset (hopen.mem_nhds ⟨hzU,hfn⟩)
  intro x hx hp
  exact hx.2 ((hdet x hx.1).mp hp)

theorem denseRange_rationalPhysicalComplexPhase : DenseRange rationalPhysicalComplexPhase := by
  let twoPi : ℂ := ((2 * Real.pi : ℝ) : ℂ)
  have hnonzero : twoPi ≠ 0 := by
    change (((2 * Real.pi : ℝ) : ℂ)) ≠ 0
    exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 from mul_ne_zero two_ne_zero Real.pi_ne_zero)
  let scale (z : ComplexPhase) : ComplexPhase := fun j => twoPi * z j
  have hscale : Function.Surjective scale := by
    intro z
    refine ⟨fun j => z j / twoPi,?_⟩
    funext j
    change twoPi * (z j / twoPi) = z j
    rw [mul_comm, div_mul_cancel₀ _ hnonzero]
  have hcont : Continuous scale := continuous_pi fun _ => continuous_const.mul (continuous_apply _)
  have hden : DenseRange (fun q : Fin 3 → GaussianRat => fun j => GaussianRat.toComplex (q j)) :=
    DenseRange.piMap fun _ => GaussianRat.denseRange_toComplex
  exact hscale.denseRange.comp hden hcont

namespace RationalTrigTensor

/-- A passing interval certificate omits every energy in its full closed
interval at its recorded complex phase. -/
theorem CertifiedSchurInterval.omits_complexFibre {A : RationalTrigTensor} {a upper : ℚ}
    (c : CertifiedSchurInterval A a upper) (hell : RealElliptic A.toTrig.field (a : ℝ))
    (hupper : ∀ x (v : Phase), ∑ i, ∑ j, A.toTrig.field x i j * (v i*v j) ≤ (upper : ℝ) * (∑ i, v i^2)) :
    ∀ E ∈ c.energyInterval, ¬ ComplexPresent A.toTrig.field A.toTrig.boundedField E
      (rationalPhysicalComplexPhase c.phase) := by
  obtain ⟨horder,hfloor,hend,hmid,hslope,hmargin⟩ := c.passes
  exact A.not_complexPresent_on_of_schurIntervalWitness c.phase a upper c.lo c.hi c.trial c.witness
    c.disjoint horder hell hupper hfloor hend hmid hslope hmargin

/-- Given an omitting complex phase, every open neighborhood of that phase
contains a Gaussian-rational phase with an exact certificate bracketing
the original real energy. -/
theorem exists_certifiedSchurInterval_in_complex_neighborhood (A : RationalTrigTensor)
    (a upper : ℚ) (ha : 0 < a) (hell : RealElliptic A.toTrig.field (a : ℝ))
    (hupper : ∀ x (v : Phase), ∑ i, ∑ j, A.toTrig.field x i j * (v i*v j) ≤ (upper : ℝ) * (∑ i, v i^2))
    (E : ℝ) (z : ComplexPhase) (hO : ¬ ComplexPresent A.toTrig.field A.toTrig.boundedField E z)
    {U : Set ComplexPhase} (hU : IsOpen U) (hz : z ∈ U) :
    ∃ c : CertifiedSchurInterval A a upper, rationalPhysicalComplexPhase c.phase ∈ U ∧ E ∈ c.energyInterior := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hopen := isOpen_complexFibreOmission A.toTrig.field A.toTrig.boundedField ha' hell E
  obtain ⟨q,hq⟩ := denseRange_rationalPhysicalComplexPhase.exists_mem_open (hU.inter hopen) ⟨z,hz,hO⟩
  obtain ⟨c,hphase,hE⟩ := A.exists_certifiedSchurInterval_of_complex_omission q a upper ha E hell hupper hq.2
  exact ⟨c,hphase.symm ▸ hq.1,hE⟩

end RationalTrigTensor
end PeriodicAcoustic
