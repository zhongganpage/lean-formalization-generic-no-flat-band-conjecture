import PeriodicAcoustic.AxialGenericityUnconditional
import PeriodicAcoustic.CompactWindowStability

/-! A generic theorem derived directly from countability for one free
constant axial entry. -/

noncomputable section

open Set Filter
open scoped Topology

namespace PeriodicAcoustic

/-- An arbitrarily small positive axial adjustment suffices at every
bounded symmetric uniformly elliptic base tensor. -/
theorem exists_small_positive_axial_adjustment (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i j, A x i j = A x j i) {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a) (j : Fin 3)
    {ε : ℝ} (hε : 0 < ε) : ∃ s ∈ Ioo (0 : ℝ) ε, NoFlatOn (affineField A (axialStiffnessField j) s) univ := by
  have hc := axialAdjustment_flat_parameters_countable A hA hsym j
  obtain ⟨t, ht, hgood⟩ := dense_iff_inter_open.mp (hc.dense_compl ℝ) (Ioo (0 : ℝ) ε)
    isOpen_Ioo (nonempty_Ioo.mpr hε)
  have heq : affineField A (axialStiffnessField j) 0 = A := by funext x i l; simp [affineField]
  have hzero : (0 : ℝ) ∈ axialAdjustmentDomain A j := ⟨a, ha, heq.symm ▸ hell⟩
  have hdom := axialAdjustmentDomain_upward A j hzero ht.1.le
  refine ⟨t, ht, ?_⟩
  by_contra hbad
  exact hgood ⟨hdom, hbad⟩

/-- In a coefficient space with a local free axial entry at each tensor,
all-energy omission is dense Gδ. This uses the single-entry theorem on
each local path. -/
theorem denseGdelta_noFlat_of_local_axial_paths {X : Type*} [TopologicalSpace X]
    (A : X → Field) (hA : ∀ x, BoundedField (A x)) (hsym : ∀ x y i j, A x y i j = A x y j i)
    (hc : ∀ i j, Continuous (fun x => fieldEntryCLM (A x) (hA x) i j))
    (hell : ∀ x, ∃ a > 0, RealElliptic (A x) a)
    (hpath : ∀ x, ∃ (j : Fin 3) (p : ℝ → X), ContinuousAt p 0 ∧ p 0 = x ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), A (p t) = affineField (A x) (axialStiffnessField j) t) :
    IsGδ {x | NoFlatOn (A x) univ} ∧ Dense {x | NoFlatOn (A x) univ} := by
  refine ⟨isGδ_noFlatOn_univ A hA hc hell, dense_of_locally_countable_bad_paths _ (fun x => ?_)⟩
  obtain ⟨j, p, hp, hp₀, hEq⟩ := hpath x
  let J := {t | A (p t) = affineField (A x) (axialStiffnessField j) t}
  refine ⟨p, hp, hp₀, J, hEq, ?_⟩
  apply (axialAdjustment_flat_parameters_countable (A x) (hA x) (hsym x) j).mono
  rintro t ⟨ht, hbad⟩
  have heq : A (p t) = affineField (A x) (axialStiffnessField j) t := ht
  have he := hell (p t)
  rw [heq] at he
  refine ⟨he, fun h => hbad ?_⟩
  change NoFlatOn (A (p t)) univ
  rw [heq]
  exact h

end PeriodicAcoustic
