import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The first phase unfolds to the channel momentum on the full line.
A shear of the second phase may depend measurably on that momentum. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace PeriodicAcoustic.Class37

private def layeredFoldMap (p : ℝ) (s : ℝ → ℝ) (r : ℤ × ℤ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.2+p*(r.2 : ℝ)+s (z.1+p*(r.1 : ℝ)),z.1+p*(r.1 : ℝ))

private def layeredUnfoldSheet (p : ℝ) (s : ℝ → ℝ) (r : ℤ × ℤ) : Set (ℝ × ℝ) :=
  {z | z.2-p*(r.1 : ℝ) ∈ Ioc 0 p ∧ z.1-s z.2-p*(r.2 : ℝ) ∈ Ioc 0 p}

private theorem layeredFoldMap_preserving (p : ℝ) (s : ℝ → ℝ) (hs : Measurable s) (r : ℤ × ℤ) :
    MeasurePreserving (layeredFoldMap p s r) volume volume := by
  let t : (ℝ × ℝ) → ℝ × ℝ := fun z => z+(p*(r.1 : ℝ),p*(r.2 : ℝ))
  have ht : MeasurePreserving t volume volume :=
    (measurePreserving_add_right (volume : Measure ℝ) (p*(r.1 : ℝ))).prod
      (measurePreserving_add_right (volume : Measure ℝ) (p*(r.2 : ℝ)))
  have hs' : MeasurePreserving (fun z : ℝ × ℝ => (z.1,z.2+s z.1)) volume volume :=
    (MeasurePreserving.id (volume : Measure ℝ)).skew_product
      (g := fun q η => η+s q) (measurable_snd.add (hs.comp measurable_fst))
      (Filter.Eventually.of_forall fun q => (measurePreserving_add_right (volume : Measure ℝ) (s q)).map_eq)
  have hswap : MeasurePreserving Prod.swap (volume : Measure (ℝ × ℝ)) volume :=
    Measure.measurePreserving_swap
  exact hswap.comp (hs'.comp ht)

private theorem layeredFoldMap_preimage_sheet (p : ℝ) (s : ℝ → ℝ) (r : ℤ × ℤ) :
    layeredFoldMap p s r ⁻¹' layeredUnfoldSheet p s r = Ioc 0 p ×ˢ Ioc 0 p := by
  ext z
  simp [layeredFoldMap,layeredUnfoldSheet,add_sub_cancel_right]

private theorem layeredUnfoldSheet_measurable (p : ℝ) (s : ℝ → ℝ) (hs : Measurable s) (r : ℤ × ℤ) :
    MeasurableSet (layeredUnfoldSheet p s r) :=
  (measurableSet_Ioc.preimage (measurable_snd.sub measurable_const)).inter
    (measurableSet_Ioc.preimage ((measurable_fst.sub (hs.comp measurable_snd)).sub measurable_const))

private theorem phase_sheet_label_unique {p x : ℝ} (hp : 0 < p) {j l : ℤ}
    (hx : x-p*(j : ℝ) ∈ Ioc 0 p) (hy : x-p*(l : ℝ) ∈ Ioc 0 p) : j = l := by
  rcases lt_trichotomy j l with h|h|h
  · have h' : (j : ℝ)+1 ≤ (l : ℝ) := by exact_mod_cast (show j+1 ≤ l by omega)
    have hd := mul_le_mul_of_nonneg_left h' hp.le
    exfalso
    linarith only [hx.2,hy.1,hd]
  · exact h
  · have h' : (l : ℝ)+1 ≤ (j : ℝ) := by exact_mod_cast (show l+1 ≤ j by omega)
    have hd := mul_le_mul_of_nonneg_left h' hp.le
    exfalso
    linarith only [hy.2,hx.1,hd]

private theorem layeredUnfoldSheet_disjoint {p : ℝ} (hp : 0 < p) (s : ℝ → ℝ) :
    Pairwise (fun j l : ℤ × ℤ => Disjoint (layeredUnfoldSheet p s j) (layeredUnfoldSheet p s l)) := by
  intro j l hne
  apply disjoint_left.mpr
  intro z hz hz'
  exact hne (Prod.ext (phase_sheet_label_unique hp hz.1 hz'.1)
    (phase_sheet_label_unique hp hz.2 hz'.2))

/-- The physical square of phases for which some integer first-channel
label and some second-phase representative lie in the transformed set.
The transformed coordinates are `(second phase, first momentum)`. -/
def shearedLayeredPhaseBad (p : ℝ) (s : ℝ → ℝ) (H : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  (Ioc 0 p ×ˢ Ioc 0 p) ∩ ⋃ r : ℤ × ℤ,
    layeredFoldMap p s r ⁻¹' (H ∩ (Ioc 0 p ×ˢ univ))

/-- Membership from a specific shifted channel and phase representative. -/
theorem mem_shearedLayeredPhaseBad_of_channel {p : ℝ} (s : ℝ → ℝ) {H : Set (ℝ × ℝ)}
    {b₁ b₂ : ℝ} (h₁ : b₁ ∈ Ioc 0 p) (h₂ : b₂ ∈ Ioc 0 p) (j l : ℤ)
    (hη : b₂+p*(l : ℝ)+s (b₁+p*(j : ℝ)) ∈ Ioc 0 p)
    (hH : (b₂+p*(l : ℝ)+s (b₁+p*(j : ℝ)),b₁+p*(j : ℝ)) ∈ H) :
    (b₁,b₂) ∈ shearedLayeredPhaseBad p s H :=
  ⟨⟨h₁,h₂⟩,mem_iUnion.mpr ⟨(j,l),hH,hη,mem_univ _⟩⟩

theorem shearedLayeredPhaseBad_measurable (p : ℝ) (s : ℝ → ℝ) (hs : Measurable s)
    {H : Set (ℝ × ℝ)} (hH : MeasurableSet H) :
    MeasurableSet (shearedLayeredPhaseBad p s H) :=
  (measurableSet_Ioc.prod measurableSet_Ioc).inter <| MeasurableSet.iUnion fun r =>
    (hH.inter (measurableSet_Ioc.prod MeasurableSet.univ)).preimage
      (layeredFoldMap_preserving p s hs r).measurable

/-- The sheared unfolded incidence bound controls physical phase volume.
The proof counts disjoint unfolded sheets, so it needs no assumptions
on uniqueness of the resonant pair of labels before unfolding. -/
theorem volume_shearedLayeredPhaseBad_le {p : ℝ} (hp : 0 < p)
    (s : ℝ → ℝ) (hs : Measurable s) {H : Set (ℝ × ℝ)} (hH : MeasurableSet H) :
    volume (shearedLayeredPhaseBad p s H) ≤ ((volume.restrict (Ioc 0 p)).prod volume) H := by
  let A := H ∩ (Ioc 0 p ×ˢ univ)
  let A' (r : ℤ × ℤ) := A ∩ layeredUnfoldSheet p s r
  have hA (r : ℤ × ℤ) : MeasurableSet (A' r) :=
    (hH.inter (measurableSet_Ioc.prod MeasurableSet.univ)).inter
      (layeredUnfoldSheet_measurable p s hs r)
  have hdis : Pairwise (fun j l => Disjoint (A' j) (A' l)) :=
    fun j l h => (layeredUnfoldSheet_disjoint hp s h).mono inter_subset_right inter_subset_right
  have hpre : shearedLayeredPhaseBad p s H = ⋃ r, layeredFoldMap p s r ⁻¹' A' r := by
    unfold shearedLayeredPhaseBad
    rw [inter_iUnion]
    congr 1
    funext r
    change (Ioc 0 p ×ˢ Ioc 0 p) ∩ layeredFoldMap p s r ⁻¹' A =
      layeredFoldMap p s r ⁻¹' (A ∩ layeredUnfoldSheet p s r)
    calc
      _ = (layeredFoldMap p s r ⁻¹' layeredUnfoldSheet p s r) ∩
          (layeredFoldMap p s r ⁻¹' A) :=
        congrArg (fun U => U ∩ layeredFoldMap p s r ⁻¹' A)
          (layeredFoldMap_preimage_sheet p s r).symm
      _ = (layeredFoldMap p s r ⁻¹' A) ∩ (layeredFoldMap p s r ⁻¹' layeredUnfoldSheet p s r) :=
        inter_comm _ _
      _ = _ := rfl
  rw [hpre]
  calc
    _ ≤ ∑' r, volume (layeredFoldMap p s r ⁻¹' A' r) := measure_iUnion_le _
    _ = ∑' r, volume (A' r) := tsum_congr (fun r =>
      (layeredFoldMap_preserving p s hs r).measure_preimage (hA r).nullMeasurableSet)
    _ = volume (⋃ r, A' r) := (measure_iUnion hdis hA).symm
    _ ≤ volume A := measure_mono (iUnion_subset fun _ => inter_subset_left)
    _ = ((volume.restrict (Ioc 0 p)).prod volume) H := by
      rw [Measure.restrict_prod_eq_prod_univ,Measure.restrict_apply hH]
      rfl

end PeriodicAcoustic.Class37

