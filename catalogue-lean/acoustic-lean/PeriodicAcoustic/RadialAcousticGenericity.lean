import PeriodicAcoustic.RadialGenericity
import PeriodicAcoustic.CompactWindowStability

/-! Measure and topology of generic no-flat-band results on admissible
finite-dimensional parameter spaces. -/

noncomputable section

open Set MeasureTheory

namespace PeriodicAcoustic

/-- Countable exceptions along anchored segments give a dense Gδ class
with full Lebesgue measure relative to the open admissible region. -/
theorem finiteArrays_generic_noFlat_of_anchored_counts {ι : Type*} [Fintype ι]
    (A : (ι → ℝ) → Field) (hA : ∀ v, BoundedField (A v)) {U : Set (ι → ℝ)} (hU : IsOpen U)
    (hc : ∀ i j, Continuous (fun v : U => fieldEntryCLM (A v.1) (hA v.1) i j))
    (hell : ∀ v ∈ U, ∃ a > 0, RealElliptic (A v) a)
    (hcount : ∀ v ∈ U, {t ∈ Icc (0 : ℝ) 1 | t • v ∈ U ∧ ¬ NoFlatOn (A (t • v)) univ}.Countable) :
    volume {v ∈ U | ¬ NoFlatOn (A v) univ} = 0 ∧
      IsGδ {v : U | NoFlatOn (A v.1) univ} ∧ Dense {v : U | NoFlatOn (A v.1) univ} := by
  let G : Set U := {v | NoFlatOn (A v.1) univ}
  let S : Set (ι → ℝ) := {v ∈ U | ¬ NoFlatOn (A v) univ}
  have hG : IsGδ G := isGδ_noFlatOn_univ (fun v : U => A v.1) (fun v => hA v.1) hc
    (fun v => hell v.1 v.2)
  have hS : MeasurableSet S := by
    have hEq : S = (Subtype.val : U → ι → ℝ) '' Gᶜ := by
      ext v
      constructor
      · rintro ⟨hv, hbad⟩
        exact ⟨⟨v, hv⟩, hbad, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨u.2, hu⟩
    rw [hEq]
    exact (MeasurableEmbedding.subtype_coe hU.measurableSet).measurableSet_image.mpr hG.measurableSet.compl
  have hnull : volume S = 0 := volume_zero_of_countable_open_segments hS (fun _ h => h.1) hU hcount
  refine ⟨hnull, hG, dense_iff_inter_open.mpr (fun Q hQ hne => ?_)⟩
  by_contra hbad
  have hsub : (Subtype.val : U → ι → ℝ) '' Q ⊆ S := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q.2, fun hgood => hbad ⟨q, hq, hgood⟩⟩
  have hpos := (hU.isOpenMap_subtype_val Q hQ).measure_pos (μ := (volume : Measure (ι → ℝ)))
    (hne.image Subtype.val)
  exact hpos.not_ge ((measure_mono hsub).trans_eq hnull)

end PeriodicAcoustic
