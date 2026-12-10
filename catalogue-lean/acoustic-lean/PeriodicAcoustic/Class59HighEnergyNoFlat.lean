import PeriodicAcoustic.Class59HighEndpoint
import PeriodicAcoustic.Class59LiteralLineGap
import PeriodicAcoustic.Class59PhysicalBlockOperator
import PeriodicAcoustic.Class59ReflectedSupport

/-! The literal high-energy comparison uses the retained signed material
bound on the original weak graph. -/

noncomputable section

open Set UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class59

open Class37

theorem normalizedPencil_injective_of_signedLower
    (e : ℝ) (β : TransversePhase) (he : (comparisonCutoff : ℝ) ≤ e)
    (hSigned : ∀ u : formGraph 0, normalizedPencil e β u = 0 →
      (inner ℂ (retainedFourierOperator (retainedPhysicalFourier (formGraphValue 0 u)))
        (retainedPhysicalFourier (formGraphValue 0 u))).re +
        axialExteriorTail 4 (formGraphValue 0 u) ≤ 0) :
    Function.Injective (normalizedPencil e β) :=
  normalizedPencil_injective_of_retainedComparisons e β he
    retainedConstantBlock_ge_gap retainedLineFourierOperator_ge_gap
    retainedFourierOperator_ge_neg_lowNegativeAllowance hSigned

theorem normalizedPencil_injective_of_finite_signedLower
    (e : ℝ) (β : TransversePhase) (he : (comparisonCutoff : ℝ) ≤ e)
    (hFinite : ∀ (J : Finset ℤ) (u : formGraph 0),
      AxialL2SupportedOn (J : Set ℤ) (formGraphValue 0 u) →
      retainedPhysicalPairing (formGraphValue 0 u) +
          (∑ n ∈ J, if n < -4 ∨ 4 ≤ n then axialTailTerm (formGraphValue 0 u) n else 0) ≤
        dividedSignedForm e β u) :
    Function.Injective (normalizedPencil e β) := by
  apply normalizedPencil_injective_of_signedLower e β he
  intro u hu
  have h := add_axialExteriorTail_le_dividedSignedForm_of_finite e β 4
    (fun v => retainedPhysicalPairing (formGraphValue 0 v))
    (retainedPhysicalPairing_continuous.comp (formGraphValue 0).continuous) hFinite u
  rw [dividedSignedForm_of_kernel e β u hu] at h
  exact h

theorem noFlatOn_highEnergy_of_reflectedSignedLower
    (hReflected : ∀ (e : ℝ) (β : TransversePhase) (S : Finset ℤ),
      (∀ n ∈ S, 1 ≤ n) → retainedPositiveLabels ⊆ S →
      ∀ u : formGraph 0,
        AxialL2SupportedOn (finiteReflectedAxialRows S : Set ℤ) (formGraphValue 0 u) →
        retainedPhysicalPairing (formGraphValue 0 u) +
          (∑ n ∈ finiteReflectedAxialRows S, if n < -4 ∨ 4 ≤ n then
            axialTailTerm (formGraphValue 0 u) n else 0) ≤ dividedSignedForm e β u) :
    NoFlatOn Class49.tensor.field (Ici (2233052*Real.pi^2)) := by
  apply noFlatOn_comparisonCutoff_of_injective_witnesses
  intro e he
  refine ⟨0, normalizedPencil_injective_of_finite_signedLower e 0 he ?_⟩
  exact finiteSignedLower_of_finiteReflectedAxialRows e 0 4 _ (hReflected e 0)

end PeriodicAcoustic.Class59
