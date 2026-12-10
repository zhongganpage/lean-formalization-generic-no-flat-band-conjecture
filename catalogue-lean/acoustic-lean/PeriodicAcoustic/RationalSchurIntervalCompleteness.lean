import PeriodicAcoustic.RationalSchurPointCompleteness
import PeriodicAcoustic.RationalSchurPhaseSelection
import PeriodicAcoustic.RationalSchurLocalInterval
import PeriodicAcoustic.RationalTrigUpperBound

/-! Exact closed-interval certificates cover the entire nonflat energy set
of a rational trigonometric tensor. Compact windows have finite covers. -/

open Set UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.RationalTrigTensor

/-- The certificate includes the exact finite data and the passing checks.
The lower and upper form bounds apply to its full physical tensor. -/
structure CertifiedSchurInterval (A : RationalTrigTensor) (a upper : ℚ) where
  phase : Fin 3 → GaussianRat
  lo : ℚ
  hi : ℚ
  retained : Finset Index
  exterior : Finset Index
  trial : SchurTrial retained exterior
  witness : SchurIntervalWitness retained
  disjoint : Disjoint exterior retained
  passes : A.SchurIntervalPasses phase a upper lo hi trial witness

namespace CertifiedSchurInterval

variable {A : RationalTrigTensor} {a upper : ℚ} (c : CertifiedSchurInterval A a upper)

noncomputable def energyInterval : Set ℝ :=
  Icc (fourierEnergyUnit * (c.lo : ℝ)) (fourierEnergyUnit * (c.hi : ℝ))

noncomputable def energyInterior : Set ℝ :=
  Ioo (fourierEnergyUnit * (c.lo : ℝ)) (fourierEnergyUnit * (c.hi : ℝ))

theorem noFlatOn_energyInterval (hell : RealElliptic A.toTrig.field (a : ℝ))
    (hupper : ∀ x (v : Phase), ∑ i, ∑ j, A.toTrig.field x i j * (v i * v j) ≤ (upper : ℝ) * (∑ i, v i^2)) :
    NoFlatOn A.toTrig.field c.energyInterval :=
  A.noFlatOn_of_schurIntervalPasses c.phase a upper c.lo c.hi c.trial c.witness c.disjoint hell hupper c.passes

end CertifiedSchurInterval

set_option maxHeartbeats 2100000 in
/-- At a fixed rational phase, omission of any real energy produces a
certificate whose rational endpoints strictly bracket that energy. -/
theorem exists_certifiedSchurInterval_of_complex_omission (A : RationalTrigTensor)
    (q : Fin 3 → GaussianRat) (a upper : ℚ) (ha : 0 < a) (E : ℝ)
    (hell : RealElliptic A.toTrig.field (a : ℝ))
    (hupper : ∀ x (v : Phase), ∑ i, ∑ j, A.toTrig.field x i j * (v i * v j) ≤ (upper : ℝ) * (∑ i, v i^2))
    (hO : ¬ ComplexPresent A.toTrig.field A.toTrig.boundedField E (rationalPhysicalComplexPhase q)) :
    ∃ c : CertifiedSchurInterval A a upper, c.phase = q ∧ E ∈ c.energyInterior := by
  let t := E / fourierEnergyUnit
  have hE : fourierEnergyUnit*t = E := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ fourierEnergyUnit_pos.ne'
  obtain ⟨h,hth⟩ := exists_rat_gt t
  have hmiss : ¬ ComplexPresent A.toTrig.field A.toTrig.boundedField (fourierEnergyUnit*t)
      (rationalPhysicalComplexPhase q) := by rwa [hE]
  obtain ⟨S,F,hFS,W,X,m,hW,_,hpass⟩ :=
    A.exists_rationalTrial_of_complex_omission q a upper h t ha hell hupper hth.le hmiss
  obtain ⟨lo,hi,hlo,hhi,_,c,hc⟩ :=
    A.exists_bracketed_schurIntervalPasses_of_massWeightedPasses q a upper h t X hFS W ha hth hW m hpass
  refine ⟨⟨q,lo,hi,S,F,X,c,hFS,hc⟩,rfl,?_⟩
  change fourierEnergyUnit * (lo : ℝ) < E ∧ E < fourierEnergyUnit * (hi : ℝ)
  rw [← hE]
  exact ⟨mul_lt_mul_of_pos_left hlo fourierEnergyUnit_pos, mul_lt_mul_of_pos_left hhi fourierEnergyUnit_pos⟩

/-- The complement of the flat energies is covered by the interiors of
exact rational interval certificates. The witness phase may be chosen real. -/
theorem not_flat_iff_exists_certifiedSchurInterval (A : RationalTrigTensor) (a upper : ℚ) (ha : 0 < a)
    (hell : RealElliptic A.toTrig.field (a : ℝ))
    (hupper : ∀ x (v : Phase), ∑ i, ∑ j, A.toTrig.field x i j * (v i * v j) ≤ (upper : ℝ) * (∑ i, v i^2))
    (E : ℝ) : ¬ Flat A.toTrig.field E ↔
      ∃ c : CertifiedSchurInterval A a upper, (∀ j, (c.phase j).im = 0) ∧ E ∈ c.energyInterior := by
  constructor
  · intro hO
    have ha' : (0 : ℝ) < a := by exact_mod_cast ha
    obtain ⟨q,hq,hmiss⟩ := exists_gaussianPhase_omission_of_not_flat
      A.toTrig.field A.toTrig.boundedField ha' hell E hO
    obtain ⟨c,hcq,hE⟩ := A.exists_certifiedSchurInterval_of_complex_omission q a upper ha E hell hupper hmiss
    exact ⟨c,hcq.symm ▸ hq,hE⟩
  · rintro ⟨c,_,hE⟩
    exact (noFlatOn_iff_not_flat _ _).mp (c.noFlatOn_energyInterval hell hupper) E (Ioo_subset_Icc_self hE)

/-- A compact window has no flat energy exactly when finitely many exact
Schur certificates cover it. Their open interiors suffice for the cover,
while each certificate itself proves exclusion on its closed interval. -/
theorem noFlatOn_compact_iff_finite_schurInterval_cover (A : RationalTrigTensor)
    (a upper : ℚ) (ha : 0 < a) (hell : RealElliptic A.toTrig.field (a : ℝ))
    (hupper : ∀ x (v : Phase), ∑ i, ∑ j, A.toTrig.field x i j * (v i * v j) ≤ (upper : ℝ) * (∑ i, v i^2))
    {K : Set ℝ} (hK : IsCompact K) : NoFlatOn A.toTrig.field K ↔
      ∃ T : Finset (CertifiedSchurInterval A a upper), K ⊆ ⋃ c ∈ T, c.energyInterior := by
  classical
  constructor
  · intro h
    have hc : K ⊆ ⋃ c : CertifiedSchurInterval A a upper, c.energyInterior := by
      intro E hE
      obtain ⟨c,_,hc⟩ := (A.not_flat_iff_exists_certifiedSchurInterval a upper ha hell hupper E).mp
        ((noFlatOn_iff_not_flat _ _).mp h E hE)
      exact mem_iUnion.mpr ⟨c,hc⟩
    exact hK.elim_finite_subcover _ (fun _ => isOpen_Ioo) hc
  · rintro ⟨T,hT⟩
    apply (noFlatOn_iff_not_flat _ _).mpr
    intro E hE
    obtain ⟨c,hc⟩ := mem_iUnion.mp (hT hE)
    obtain ⟨_,hc⟩ := mem_iUnion.mp hc
    exact (noFlatOn_iff_not_flat _ _).mp (c.noFlatOn_energyInterval hell hupper) E (Ioo_subset_Icc_self hc)

/-- One choice of rational form bounds suffices for the completeness theorem
on every compact window of a uniformly elliptic rational tensor. -/
theorem exists_rational_floor_with_finite_schurInterval_cover_iff (A : RationalTrigTensor)
    {α : ℝ} (hα : 0 < α) (hell : RealElliptic A.toTrig.field α) :
    ∃ a : ℚ, 0 < a ∧ RealElliptic A.toTrig.field (a : ℝ) ∧
      ∀ K : Set ℝ, IsCompact K → (NoFlatOn A.toTrig.field K ↔
        ∃ T : Finset (CertifiedSchurInterval A a A.rationalUpperBound), K ⊆ ⋃ c ∈ T, c.energyInterior) := by
  obtain ⟨a,ha,_,hA⟩ := A.exists_rational_elliptic_lower hα hell
  exact ⟨a,ha,hA,fun _ hK =>
    A.noFlatOn_compact_iff_finite_schurInterval_cover a A.rationalUpperBound ha hA A.rationalUpperBound_spec hK⟩

end PeriodicAcoustic.RationalTrigTensor
