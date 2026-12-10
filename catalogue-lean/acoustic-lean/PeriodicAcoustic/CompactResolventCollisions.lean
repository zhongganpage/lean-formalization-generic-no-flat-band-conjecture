import PeriodicAcoustic.PhysicalAffineCurveClosure
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

/-! On a compact parameter and energy window, nonzero shared eigenvalues
of compact resolvents define a compact relation. -/

noncomputable section

open Set Filter Module
open scoped Topology BoundedContinuousFunction

namespace PeriodicAcoustic

/-- A nonzero spectral parameter of a compact operator is an eigenvalue
exactly when the bounded spectral pencil is noninvertible. -/
theorem compactOperator_hasEigenvalue_iff_not_isUnit {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hT : IsCompactOperator T) {μ : ℂ} (hμ : μ ≠ 0) :
    End.HasEigenvalue T.toLinearMap μ ↔ ¬ IsUnit (μ • (1 : H →L[ℂ] H) - T) := by
  rw [hT.hasEigenvalue_iff_mem_spectrum hμ, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]

/-- A continuous family of pairs of compact operators has a compact common
eigenvalue relation on a compact domain if the spectral parameter is
continuous and nonzero there. -/
theorem isCompact_common_nonzero_eigenvalue_relation {Y H : Type*} [TopologicalSpace Y]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {P : Set Y} (hP : IsCompact P) {T U : Y → H →L[ℂ] H} {μ : Y → ℂ}
    (hcT : ContinuousOn T P) (hcU : ContinuousOn U P) (hcμ : ContinuousOn μ P)
    (hspec : ∀ p ∈ P, μ p ≠ 0 ∧ IsCompactOperator (T p) ∧ IsCompactOperator (U p)) :
    IsCompact {p ∈ P | End.HasEigenvalue (T p).toLinearMap (μ p) ∧
      End.HasEigenvalue (U p).toLinearMap (μ p)} := by
  let : CompactSpace P := isCompact_iff_compactSpace.mp hP
  let O := H →L[ℂ] H
  let Q (F : Y → O) (p : P) := μ p • (1 : O) - F p
  let B := {p : P | ¬ IsUnit (Q T p) ∧ ¬ IsUnit (Q U p)}
  have hc (F : Y → O) (hF : ContinuousOn F P) : Continuous (Q F) :=
    ((continuousOn_iff_continuous_domRestrict.mp hcμ).smul continuous_const).sub
      (continuousOn_iff_continuous_domRestrict.mp hF)
  have hu : IsOpen {x : O | IsUnit x} := Units.isOpen (R := O)
  have hB : IsClosed B :=
    (hu.preimage (hc T hcT)).isClosed_compl.inter (hu.preimage (hc U hcU)).isClosed_compl
  have he : Subtype.val '' B = {p ∈ P | End.HasEigenvalue (T p).toLinearMap (μ p) ∧
      End.HasEigenvalue (U p).toLinearMap (μ p)} := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      obtain ⟨hne,hkT,hkU⟩ := hspec q q.property
      exact ⟨q.property, (compactOperator_hasEigenvalue_iff_not_isUnit hkT hne).mpr hq.1,
        (compactOperator_hasEigenvalue_iff_not_isUnit hkU hne).mpr hq.2⟩
    · rintro ⟨hp,hpT,hpU⟩
      obtain ⟨hne,hkT,hkU⟩ := hspec p hp
      exact ⟨⟨p,hp⟩, ⟨(compactOperator_hasEigenvalue_iff_not_isUnit hkT hne).mp hpT,
        (compactOperator_hasEigenvalue_iff_not_isUnit hkU hne).mp hpU⟩, rfl⟩
  rw [← he]
  exact hB.isCompact.image continuous_subtype_val

/-- Apply compact spectral detection to the joint closure of physical
resolvent curves at two phases. The real parameter map can be the
adjustment itself or a logarithmic chart. -/
theorem isCompact_common_eigenvalue_relation_of_physical_curves
    (B : Field) (hB : BoundedField B) (hBs : ∀ x i j, B x i j = B x j i) (k l : Phase)
    {K : Set ℂ} {a : ℝ} (ha : 0 < a)
    {D : Set ((K →ᵇ (CellL2 →L[ℂ] CellL2)) × (K →ᵇ (CellL2 →L[ℂ] CellL2)))}
    (hD : IsCompact D) (hDsub : D ⊆ closure (symmetricAffineResolventCurves B hB k K a) ×ˢ
      closure (symmetricAffineResolventCurves B hB l K a))
    {P : Set (ℝ × ℝ)} (hP : IsCompact P) {s : ℝ × ℝ → ℝ} (hs : Continuous s)
    (hsK : ∀ p ∈ P, (s p : ℂ) ∈ interior K) {μ : ℝ × ℝ → ℂ}
    (hμ : ContinuousOn μ P) (hμne : ∀ p ∈ P, μ p ≠ 0) :
    IsCompact {q ∈ D ×ˢ P |
      End.HasEigenvalue (extendBoundedCurve q.1.1 (s q.2 : ℂ)).toLinearMap (μ q.2) ∧
      End.HasEigenvalue (extendBoundedCurve q.1.2 (s q.2 : ℂ)).toLinearMap (μ q.2)} := by
  let F := K →ᵇ (CellL2 →L[ℂ] CellL2)
  let Y := (F × F) × (ℝ × ℝ)
  let J₀ (q : Y) := (q.1.1,(s q.2 : ℂ))
  let J₁ (q : Y) := (q.1.2,(s q.2 : ℂ))
  have hsC : Continuous (fun q : Y => (s q.2 : ℂ)) :=
    Complex.continuous_ofReal.comp (hs.comp continuous_snd)
  have hc₀ : Continuous J₀ := (continuous_fst.comp continuous_fst).prodMk hsC
  have hc₁ : Continuous J₁ := (continuous_snd.comp continuous_fst).prodMk hsC
  have hsub (p : Y) (hp : p ∈ D ×ˢ P) : (s p.2 : ℂ) ∈ interior K := hsK p.2 hp.2
  apply isCompact_common_nonzero_eigenvalue_relation (hD.prod hP)
  · intro p hp
    exact ((continuousAt_uncurry_extendBoundedCurve p.1.1 (hsub p hp)).comp
      (f := J₀) hc₀.continuousAt).continuousWithinAt
  · intro p hp
    exact ((continuousAt_uncurry_extendBoundedCurve p.1.2 (hsub p hp)).comp
      (f := J₁) hc₁.continuousAt).continuousWithinAt
  · exact hμ.comp continuous_snd.continuousOn fun _ hp => hp.2
  · intro p hp
    have hpK := interior_subset (hsub p hp)
    exact ⟨hμne p.2 hp.2,
      (real_properties_extendBoundedCurve_of_symmetricAffineResolventCurves_closure B hB hBs k ha
        (hDsub hp.1).1 hpK).1,
      (real_properties_extendBoundedCurve_of_symmetricAffineResolventCurves_closure B hB hBs l ha
        (hDsub hp.1).2 hpK).1⟩

end PeriodicAcoustic
