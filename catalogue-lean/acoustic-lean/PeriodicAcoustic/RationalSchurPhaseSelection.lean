import PeriodicAcoustic.JointFibreDeterminant
import PeriodicAcoustic.RationalComplexFourier

/-! Real phase omission is open, including as the energy varies. Density
then gives a rational phase at every nonflat real energy. -/

open Set
open scoped Topology

namespace PeriodicAcoustic

/-- The omission set in real phase and energy is open for an elliptic field. -/
theorem isOpen_realFibreOmission (A : Field) (hA : BoundedField A) {a : ℝ} (ha : 0 < a)
    (hell : RealElliptic A a) : IsOpen {p : Phase × ℝ | ¬ Present A p.1 p.2} := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  obtain ⟨U, hU, hpU, D, hD, hdet⟩ := exists_local_joint_fibre_determinant A hA ha hell p
  have hDn : D p ≠ 0 := fun hz => hp ((hdet p hpU).2 hz)
  have hOpen : IsOpen (U ∩ D ⁻¹' ({0} : Set ℂ)ᶜ) :=
    hD.continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton
  apply Filter.mem_of_superset (hOpen.mem_nhds ⟨hpU, hDn⟩)
  intro s hs hP
  exact hs.2 ((hdet s hs.1).mp hP)

/-- A real phase represented by rational normalized Fourier coordinates. -/
noncomputable def normalizedRationalRealPhase (p : Fin 3 → ℚ) : Phase := physicalPhase (fun j => (p j : ℝ))

theorem denseRange_normalizedRationalRealPhase : DenseRange normalizedRationalRealPhase := by
  have hrat : DenseRange (fun p : Fin 3 → ℚ => fun j => (p j : ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  have hscale : Function.Surjective physicalPhase := by
    intro p
    refine ⟨fun j => p j / (2 * Real.pi), ?_⟩
    funext j
    simp only [physicalPhase]
    have hp : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    field_simp [hp]
  have hc : Continuous physicalPhase := by unfold physicalPhase; fun_prop
  exact hscale.denseRange.comp hrat hc

/-- Every nonflat energy of a bounded elliptic tensor is omitted at a
phase with rational normalized real components. -/
theorem exists_rationalRealPhase_omission_of_not_flat (A : Field) (hA : BoundedField A)
    {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a) (E : ℝ) (hmiss : ¬ Flat A E) :
    ∃ p : Fin 3 → ℚ, ¬ Present A (normalizedRationalRealPhase p) E := by
  have hcont : Continuous (fun p : Phase => (p,E)) := continuous_id.prodMk continuous_const
  have hop : IsOpen {p : Phase | ¬ Present A p E} := (isOpen_realFibreOmission A hA ha hell).preimage hcont
  obtain ⟨p,hp⟩ : ∃ p, ¬ Present A p E := not_forall.mp hmiss
  exact denseRange_normalizedRationalRealPhase.exists_mem_open hop ⟨p,hp⟩

/-- The rational real phase can be used in the Gaussian-rational checker. -/
theorem exists_gaussianPhase_omission_of_not_flat (A : Field) (hA : BoundedField A)
    {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a) (E : ℝ) (hmiss : ¬ Flat A E) :
    ∃ q : Fin 3 → GaussianRat, (∀ j, (q j).im = 0) ∧
      ¬ ComplexPresent A hA E (rationalPhysicalComplexPhase q) := by
  obtain ⟨p,hp⟩ := exists_rationalRealPhase_omission_of_not_flat A hA ha hell E hmiss
  refine ⟨fun j => QuadraticAlgebra.C (p j), fun _ => rfl, ?_⟩
  have heq : rationalPhysicalComplexPhase (fun j => QuadraticAlgebra.C (p j)) =
      fun j => (normalizedRationalRealPhase p j : ℂ) := by
    funext j
    simp [rationalPhysicalComplexPhase, normalizedRationalRealPhase, physicalPhase]
  rw [heq, complexPresent_real_iff]
  exact hp

/-- Omission at an arbitrary complex phase guarantees omission at some
rational normalized phase with zero imaginary part. -/
theorem exists_gaussianPhase_omission_of_complex_omission (A : Field) (hA : BoundedField A)
    {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a) (E : ℝ) {z : Fin 3 → ℂ}
    (hmiss : ¬ ComplexPresent A hA E z) :
    ∃ q : Fin 3 → GaussianRat, (∀ j, (q j).im = 0) ∧
      ¬ ComplexPresent A hA E (rationalPhysicalComplexPhase q) := by
  apply exists_gaussianPhase_omission_of_not_flat A hA ha hell E
  intro h
  exact hmiss ((flat_iff_complex_persistence A hA a ha hell E).mp h z)

end PeriodicAcoustic
