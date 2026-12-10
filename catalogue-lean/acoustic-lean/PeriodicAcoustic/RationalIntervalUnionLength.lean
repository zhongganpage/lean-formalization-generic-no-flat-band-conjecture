import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort
import PeriodicAcoustic.EtaEffectiveExceptionalAvoidance

/-! The Lebesgue measure of a finite rational interval union is computed
exactly by sorting the endpoints and adding the uncovered lengths. -/

open Set Filter MeasureTheory
open scoped ENNReal

namespace PeriodicAcoustic

private def halfOpenUnion : List (ℚ × ℚ) → Set ℝ
  | [] => ∅
  | p :: ps => Ico (p.1 : ℝ) (p.2 : ℝ) ∪ halfOpenUnion ps

private def closedUnionList : List (ℚ × ℚ) → Set ℝ
  | [] => ∅
  | p :: ps => Icc (p.1 : ℝ) (p.2 : ℝ) ∪ closedUnionList ps

private theorem mem_halfOpenUnion {ps : List (ℚ × ℚ)} {x : ℝ} :
    x ∈ halfOpenUnion ps ↔ ∃ p ∈ ps, x ∈ Ico (p.1 : ℝ) (p.2 : ℝ) := by
  induction ps with
  | nil => simp [halfOpenUnion]
  | cons p ps ih => simp [halfOpenUnion, ih, or_and_right, exists_or, eq_comm]

private theorem mem_closedUnionList {ps : List (ℚ × ℚ)} {x : ℝ} :
    x ∈ closedUnionList ps ↔ ∃ p ∈ ps, x ∈ Icc (p.1 : ℝ) (p.2 : ℝ) := by
  induction ps with
  | nil => simp [closedUnionList]
  | cons p ps ih => simp [closedUnionList, ih, or_and_right, exists_or, eq_comm]

private theorem measurableSet_halfOpenUnion (ps : List (ℚ × ℚ)) : MeasurableSet (halfOpenUnion ps) := by
  induction ps with
  | nil => exact MeasurableSet.empty
  | cons p ps ih => exact measurableSet_Ico.union ih

private theorem halfOpenUnion_ae_eq_closedUnionList (ps : List (ℚ × ℚ)) :
    halfOpenUnion ps =ᵐ[(volume : Measure ℝ)] closedUnionList ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact (Ico_ae_eq_Icc (μ := volume)).union ih

/-- At each step, count only the part past the previous rightmost
covered endpoint. Start at the first interval's left endpoint. -/
private def sweepLength (cut : ℚ) : List (ℚ × ℚ) → ℚ
  | [] => 0
  | p :: ps => max (p.2 - max cut p.1) 0 + sweepLength (max cut p.2) ps

private theorem sweepLength_nonneg (ps : List (ℚ × ℚ)) (cut : ℚ) : 0 ≤ sweepLength cut ps := by
  induction ps generalizing cut with
  | nil => exact le_rfl
  | cons p ps ih => exact add_nonneg (le_max_right _ _) (ih _)

private theorem split_halfOpenUnion {p : ℚ × ℚ} {ps : List (ℚ × ℚ)} (cut : ℚ)
    (hfirst : ∀ q ∈ ps, p.1 ≤ q.1) :
    halfOpenUnion (p :: ps) ∩ Ici (cut : ℝ) =
      Ico ((max cut p.1 : ℚ) : ℝ) (p.2 : ℝ) ∪
        (halfOpenUnion ps ∩ Ici ((max cut p.2 : ℚ) : ℝ)) := by
  ext x
  simp only [halfOpenUnion, Rat.cast_max, mem_inter_iff, mem_Ici, mem_Ico, mem_union, max_le_iff]
  constructor
  · rintro ⟨h, hcut⟩
    rcases h with hp | htail
    · exact Or.inl ⟨⟨hcut, hp.1⟩, hp.2⟩
    · by_cases hx : x < (p.2 : ℝ)
      · obtain ⟨q, hq, hxq⟩ := mem_halfOpenUnion.mp htail
        have hleft : (p.1 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast hfirst q hq
        exact Or.inl ⟨⟨hcut, hleft.trans hxq.1⟩, hx⟩
      · exact Or.inr ⟨htail, ⟨hcut, le_of_not_gt hx⟩⟩
  · rintro (h | h)
    · exact ⟨Or.inl ⟨h.1.2, h.2⟩, h.1.1⟩
    · exact ⟨Or.inr h.1, h.2.1⟩

private theorem volume_halfOpenUnion_inter_Ici_eq_sweepLength (ps : List (ℚ × ℚ))
    (hps : ps.Pairwise (fun p q => p.1 ≤ q.1)) (cut : ℚ) :
    volume (halfOpenUnion ps ∩ Ici (cut : ℝ)) = ENNReal.ofReal (sweepLength cut ps : ℝ) := by
  induction ps generalizing cut with
  | nil => simp [halfOpenUnion, sweepLength]
  | cons p ps ih =>
    obtain ⟨hfirst, htail⟩ := List.pairwise_cons.mp hps
    have hd : Disjoint (Ico ((max cut p.1 : ℚ) : ℝ) (p.2 : ℝ))
        (halfOpenUnion ps ∩ Ici ((max cut p.2 : ℚ) : ℝ)) := by
      refine disjoint_left.mpr fun x hx hr => not_lt_of_ge ?_ hx.2
      have hmax : (p.2 : ℝ) ≤ ((max cut p.2 : ℚ) : ℝ) := by exact_mod_cast le_max_right cut p.2
      exact hmax.trans hr.2
    rw [split_halfOpenUnion cut hfirst,
      measure_union hd ((measurableSet_halfOpenUnion ps).inter measurableSet_Ici), Real.volume_Ico, ih htail,
      sweepLength, Rat.cast_add,
      ENNReal.ofReal_add (by exact_mod_cast le_max_right (p.2 - max cut p.1) 0)
        (by exact_mod_cast sweepLength_nonneg ps (max cut p.2))]
    simp [Rat.cast_max]

private def sortedRationalIntervals (F : Finset (ℚ × ℚ)) : List (ℚ × ℚ) :=
  ((F.map toLex.toEmbedding).sort).map ofLex

private theorem sortedRationalIntervals_pairwise (F : Finset (ℚ × ℚ)) :
    (sortedRationalIntervals F).Pairwise (fun p q => p.1 ≤ q.1) := by
  rw [sortedRationalIntervals, List.pairwise_map]
  exact (Finset.pairwise_sort _ _).imp fun h => Prod.Lex.monotone_fst _ _ h

private theorem mem_sortedRationalIntervals {F : Finset (ℚ × ℚ)} {p : ℚ × ℚ} :
    p ∈ sortedRationalIntervals F ↔ p ∈ F := by
  simp [sortedRationalIntervals, List.mem_map]

/-- Compute the length of a finite union by a lexicographic sort followed by
one linear sweep. The result is exact for overlaps, contacts and empty intervals. -/
def rationalClosedUnionLength (F : Finset (ℚ × ℚ)) : ℚ :=
  match sortedRationalIntervals F with
  | [] => 0
  | p :: ps => sweepLength p.1 (p :: ps)

theorem rationalClosedUnionLength_nonneg (F : Finset (ℚ × ℚ)) : 0 ≤ rationalClosedUnionLength F := by
  unfold rationalClosedUnionLength
  split
  · exact le_rfl
  · exact sweepLength_nonneg _ _

theorem volume_rationalClosedUnion_eq_length (F : Finset (ℚ × ℚ)) :
    volume (rationalClosedUnion F) = ENNReal.ofReal (rationalClosedUnionLength F : ℝ) := by
  unfold rationalClosedUnionLength
  generalize hsort : sortedRationalIntervals F = ps
  have hps : ps.Pairwise (fun p q => p.1 ≤ q.1) := hsort ▸ sortedRationalIntervals_pairwise F
  have hclosed : closedUnionList ps = rationalClosedUnion F := by
    ext x
    rw [mem_closedUnionList, rationalClosedUnion, mem_iUnion₂]
    simp only [exists_prop]
    exact exists_congr fun p => and_congr_left' (hsort ▸ mem_sortedRationalIntervals)
  rw [← hclosed, ← measure_congr (halfOpenUnion_ae_eq_closedUnionList ps)]
  cases ps with
  | nil => simp [halfOpenUnion]
  | cons p ps =>
    have hcut : halfOpenUnion (p :: ps) ∩ Ici (p.1 : ℝ) = halfOpenUnion (p :: ps) := by
      apply inter_eq_left.mpr
      intro x hx
      obtain ⟨q, hq, hxq⟩ := mem_halfOpenUnion.mp hx
      have hleft : p.1 ≤ q.1 := by
        rcases List.mem_cons.mp hq with rfl | hq
        · exact le_rfl
        · exact (List.pairwise_cons.mp hps).1 q hq
      exact (by exact_mod_cast hleft : (p.1 : ℝ) ≤ (q.1 : ℝ)).trans hxq.1
    rw [← hcut]
    exact volume_halfOpenUnion_inter_Ici_eq_sweepLength _ hps _

theorem volume_rationalClosedUnion_toReal (F : Finset (ℚ × ℚ)) :
    (volume (rationalClosedUnion F)).toReal = (rationalClosedUnionLength F : ℝ) := by
  rw [volume_rationalClosedUnion_eq_length, ENNReal.toReal_ofReal]
  exact_mod_cast rationalClosedUnionLength_nonneg F

/-- Check the retained fraction by rational arithmetic, including when
one of the two interval unions has zero measure. -/
def rationalClosedUnionRetains (fraction : ℚ) (before after : Finset (ℚ × ℚ)) : Bool :=
  decide (fraction * rationalClosedUnionLength before ≤ rationalClosedUnionLength after)

theorem rationalClosedUnionRetains_iff {fraction : ℚ} (hf : 0 ≤ fraction)
    (before after : Finset (ℚ × ℚ)) :
    rationalClosedUnionRetains fraction before after = true ↔
      ENNReal.ofReal (fraction : ℝ) * volume (rationalClosedUnion before) ≤
        volume (rationalClosedUnion after) := by
  have hf' : (0 : ℝ) ≤ fraction := by exact_mod_cast hf
  have ha : (0 : ℝ) ≤ rationalClosedUnionLength after := by
    exact_mod_cast rationalClosedUnionLength_nonneg after
  rw [rationalClosedUnionRetains, decide_eq_true_eq, volume_rationalClosedUnion_eq_length,
    volume_rationalClosedUnion_eq_length, ← ENNReal.ofReal_mul hf', ENNReal.ofReal_le_ofReal_iff ha]
  exact_mod_cast Iff.rfl

end PeriodicAcoustic
