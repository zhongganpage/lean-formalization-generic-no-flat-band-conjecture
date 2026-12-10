import PeriodicAcoustic.EtaTranscendentalSets
import PeriodicAcoustic.NestedRationalUnionSearch

/-! The executable positive-measure selection of Class 116 for the literal
tensor, conditional on the all-energy anchor and a Boolean interval checker
with soundness and completeness on compact stage-good cells. -/

open Set MeasureTheory
open scoped ENNReal

namespace PeriodicAcoustic.Inertia.R159

private theorem rationalClosedUnion_singleInterval (l r : ℚ) :
    rationalClosedUnion ([(l,r)] : List (ℚ × ℚ)).toFinset = Icc (l : ℝ) (r : ℝ) := by
  simp [rationalClosedUnion]

/-- Finiteness of the Class 102 exceptions and polynomial roots implies
termination of the union search whenever stage-good compact rational cells
have finite codes. The Boolean verifier may use arbitrary finite subpanels. -/
theorem etaUnionSearchComplete_of_class49_anchor (hanchor : NoFlatOn Class49.tensor.field univ)
    (test : ℕ → ℚ × ℚ → ℕ → Bool) {l r : ℚ} (hl : -1 < l) (hr : r < 1)
    (hcomplete : RationalUnionCertificateComplete test [(l,r)] etaStageGood) :
    RationalUnionSearchComplete test [(l,r)] := by
  apply rationalUnionSearchComplete_of_open_full test [(l,r)] etaStageGood isOpen_etaStageGood _ hcomplete
  intro n
  rw [rationalClosedUnion_singleInterval]
  exact (finite_sdiff_etaStageGood_of_class49_anchor hanchor (by exact_mod_cast hl)
    (by exact_mod_cast hr) n).countable.measure_zero volume

/-- With the Class 49 anchor and an exhaustive sound finite code checker,
the executable interval lists define a closed positive-measure set of
transcendental amplitudes for the literal tensor at every energy. -/
theorem eta_transcendental_noFlat_executable_union_of_class49_anchor
    (hanchor : NoFlatOn Class49.tensor.field univ) (test : ℕ → ℚ × ℚ → ℕ → Bool)
    {l r : ℚ} (hl : -1 < l) (hlr : l < r) (hr : r < 1)
    (hcomplete : RationalUnionCertificateComplete test [(l,r)] etaStageGood)
    (hsound : RationalUnionCertificateSound test [(l,r)] etaStageGood) :
    let hsearch := etaUnionSearchComplete_of_class49_anchor hanchor test hl hr hcomplete
    let L (n : ℕ) := (nestedRationalUnion test [(l,r)] hsearch n).val
    let K (n : ℕ) := rationalClosedUnion (L n).toFinset
    L 0 = [(l,r)] ∧ (∀ n, K (n+1) ⊆ interior (K n)) ∧
      IsClosed (⋂ n, K n) ∧
      (∀ η ∈ (⋂ n, K n), η ∈ Icc (l : ℝ) (r : ℝ) ∧ Transcendental ℤ η ∧ NoFlatOn (etaField η) univ) ∧
      ENNReal.ofReal (3/4) * volume (Icc (l : ℝ) (r : ℝ)) ≤ volume (⋂ n, K n) ∧
      0 < volume (⋂ n, K n) := by
  dsimp only
  let init : List (ℚ × ℚ) := [(l,r)]
  let hsearch := etaUnionSearchComplete_of_class49_anchor hanchor test hl hr hcomplete
  let L (n : ℕ) := (nestedRationalUnion test init hsearch n).val
  let K (n : ℕ) := rationalClosedUnion (L n).toFinset
  have hJ : rationalClosedUnion init.toFinset = Icc (l : ℝ) (r : ℝ) := rationalClosedUnion_singleInterval l r
  have hpositive : 0 < volume (rationalClosedUnion init.toFinset) := by
    rw [hJ,Real.volume_Icc,ENNReal.ofReal_pos,sub_pos]
    exact_mod_cast hlr
  obtain ⟨hclosed,hsub,hmeasure,hpos⟩ := nestedRationalUnion_closed_positive_measure test init hsearch
    hpositive etaStageGood hsound
  have hmeasure' : ENNReal.ofReal (3/4) * volume (Icc (l : ℝ) (r : ℝ)) ≤ volume (⋂ n, K n) := by
    calc
      _ = ENNReal.ofReal (3/4) * volume (rationalClosedUnion init.toFinset) := by rw [hJ]
      _ ≤ _ := hmeasure
  refine ⟨rfl,?_,hclosed,?_,hmeasure',hpos⟩
  · intro n
    obtain ⟨candidate,heq,hpass⟩ := nestedRationalUnion_stage test init hsearch n
    change L (n+1) = candidate.map Prod.fst at heq
    change K (n+1) ⊆ interior (K n)
    dsimp only [K]
    rw [heq]
    exact rationalUnionStage_subset_interior test n (L n) candidate hpass
  · intro η hη
    obtain ⟨hηJ,hηgood⟩ := hsub hη
    exact ⟨hJ ▸ hηJ,transcendental_and_noFlat_of_mem_all_etaStageGood (mem_iInter.mp hηgood)⟩

end PeriodicAcoustic.Inertia.R159
