import PeriodicAcoustic.JointFibreDeterminant
import PeriodicAcoustic.PotentialFibre

/-! Closed phase–energy incidence for the actual weak fibre with a
fixed bounded potential. This includes continuous padded phase maps. -/

noncomputable section

open Filter Set
open scoped Topology BigOperators

namespace PeriodicAcoustic

def jointPotentialFibrePencil (A : Field) (hA : BoundedField A)
    (W : CellL2 →L[ℂ] CellL2) (p : ComplexPhaseEnergy) : formGraph 0 →L[ℂ] formGraph 0 :=
  jointFibrePencil A hA p + (formGraphValue 0).adjoint.comp (W.comp (formGraphValue 0))

theorem jointPotentialFibrePencil_realEnergy (A : Field) (hA : BoundedField A)
    (W : CellL2 →L[ℂ] CellL2) (z : ComplexPhase) (E : ℝ) :
    jointPotentialFibrePencil A hA W (z,(E : ℂ)) = complexPencilWithPotential A hA E W z := by
  unfold jointPotentialFibrePencil
  rw [jointFibrePencil_realEnergy]
  rfl

theorem analyticAt_jointPotentialFibrePencil (A : Field) (hA : BoundedField A)
    (W : CellL2 →L[ℂ] CellL2) (p : ComplexPhaseEnergy) :
    AnalyticAt ℂ (jointPotentialFibrePencil A hA W) p :=
  (analyticAt_jointFibrePencil A hA p).fun_add analyticAt_const

/-- Near any real phase and energy, the actual weak incidence condition
with potential is the zero set of a jointly analytic determinant. -/
theorem exists_local_joint_potential_fibre_determinant (A : Field) (hA : BoundedField A)
    {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a) (W : CellL2 →L[ℂ] CellL2)
    (center : Phase × ℝ) :
    ∃ U : Set (Phase × ℝ), IsOpen U ∧ center ∈ U ∧ ∃ D : Phase × ℝ → ℂ,
      AnalyticOnNhd ℝ D U ∧ ∀ p ∈ U, PresentWithPotential A W p.1 p.2 ↔ D p = 0 := by
  let q := realPhaseEnergy center
  let R := ∑ i, ‖q.1 i‖
  obtain ⟨K,hK⟩ := exists_uniform_isUnit_potential_compression A hA a ha hell W center.2 R
  have hUnit : IsUnit ((exteriorGraph 0 (modeCube K)).orthogonalProjectionOnto.comp
      ((jointPotentialFibrePencil A hA W q).comp (exteriorGraph 0 (modeCube K)).subtypeL)) := by
    change IsUnit ((exteriorGraph 0 (modeCube K)).orthogonalProjectionOnto.comp
      ((jointPotentialFibrePencil A hA W (q.1,(center.2 : ℂ))).comp
        (exteriorGraph 0 (modeCube K)).subtypeL))
    rw [jointPotentialFibrePencil_realEnergy]
    exact hK q.1 (fun i => Finset.single_le_sum (fun j _ => norm_nonneg (q.1 j))
      (Finset.mem_univ i)) _ le_rfl
  obtain ⟨V,hq,hV,_,D,hD,hker⟩ := local_holomorphic_det_of_analytic_pencil _
    (analyticAt_jointPotentialFibrePencil A hA W) q (modeCube K) hUnit
  have hi : Continuous realPhaseEnergy :=
    continuous_iff_continuousAt.mpr (fun p => (analyticAt_realPhaseEnergy p).continuousAt)
  refine ⟨realPhaseEnergy ⁻¹' V,hV.preimage hi,hq,D ∘ realPhaseEnergy,?_,?_⟩
  · exact fun p hp => ((hD (realPhaseEnergy p) hp).restrictScalars (𝕜 := ℝ)).comp
      (analyticAt_realPhaseEnergy p)
  · intro p hp
    have he := hker (realPhaseEnergy p) hp
    change (∃ u : formGraph 0, u ≠ 0 ∧
      jointPotentialFibrePencil A hA W ((fun i => (p.1 i : ℂ)),(p.2 : ℂ)) u = 0) ↔ _ at he
    rw [jointPotentialFibrePencil_realEnergy] at he
    exact (presentWithPotential_iff_real_pencil A hA W p.2 p.1).trans he

theorem isClosed_presentWithPotential_phaseEnergy (A : Field) (hA : BoundedField A)
    {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a) (W : CellL2 →L[ℂ] CellL2) :
    IsClosed {p : Phase × ℝ | PresentWithPotential A W p.1 p.2} := by
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro p hp
  obtain ⟨U,hU,hpU,D,hD,hdet⟩ := exists_local_joint_potential_fibre_determinant A hA ha hell W p
  have hpD : D p ≠ 0 := fun h => hp ((hdet p hpU).mpr h)
  have hDne : ∀ᶠ q in 𝓝 p, D q ≠ 0 := (hD p hpU).continuousAt.tendsto.eventually
    (isClosed_singleton.isOpen_compl.mem_nhds
      (show D p ∈ ({0} : Set ℂ)ᶜ from hpD))
  filter_upwards [hU.mem_nhds hpU,hDne] with q hq hne
  exact fun hq' => hne ((hdet q hq).mp hq')

/-- The generic form covers both phase padding from two dimensions and
any other continuous real phase chart. -/
theorem isClosed_presentWithPotential_along {X : Type*} [TopologicalSpace X]
    (A : Field) (hA : BoundedField A) {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a)
    (W : CellL2 →L[ℂ] CellL2) (phase : X → Phase) (hphase : Continuous phase) :
    IsClosed {p : X × ℝ | PresentWithPotential A W (phase p.1) p.2} :=
  (isClosed_presentWithPotential_phaseEnergy A hA ha hell W).preimage
    ((hphase.comp continuous_fst).prodMk continuous_snd)

theorem isCompact_presentWithPotential_window_along {X : Type*} [TopologicalSpace X]
    (A : Field) (hA : BoundedField A) {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a)
    (W : CellL2 →L[ℂ] CellL2) (phase : X → Phase) (hphase : Continuous phase)
    {K : Set X} {I : Set ℝ} (hK : IsCompact K) (hI : IsCompact I) :
    IsCompact {p : X × ℝ | p.1 ∈ K ∧ p.2 ∈ I ∧ PresentWithPotential A W (phase p.1) p.2} := by
  convert (hK.prod hI).inter_right (isClosed_presentWithPotential_along A hA ha hell W phase hphase) using 1
  ext p
  simp only [mem_inter_iff,mem_prod,mem_ofPred_eq,and_assoc]

/-- A compact phase set and compact energy window give a compact set of
phases with at least one incidence in the energy window. -/
theorem isCompact_potentialPhaseSet_along {X : Type*} [TopologicalSpace X]
    (A : Field) (hA : BoundedField A) {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a)
    (W : CellL2 →L[ℂ] CellL2) (phase : X → Phase) (hphase : Continuous phase)
    {K : Set X} {I : Set ℝ} (hK : IsCompact K) (hI : IsCompact I) :
    IsCompact {x : X | x ∈ K ∧ ∃ E ∈ I, PresentWithPotential A W (phase x) E} := by
  convert (isCompact_presentWithPotential_window_along A hA ha hell W phase hphase hK hI).image
    (continuous_fst : Continuous (Prod.fst : X × ℝ → X)) using 1
  ext x
  simp only [mem_ofPred_eq,mem_image]
  constructor
  · rintro ⟨hx,E,hE,hpres⟩
    exact ⟨(x,E),⟨hx,hE,hpres⟩,rfl⟩
  · rintro ⟨⟨y,E⟩,⟨hy,hE,hpres⟩,rfl⟩
    exact ⟨hy,E,hE,hpres⟩

end PeriodicAcoustic
