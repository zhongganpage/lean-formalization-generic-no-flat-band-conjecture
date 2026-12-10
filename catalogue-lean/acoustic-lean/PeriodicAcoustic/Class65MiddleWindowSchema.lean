import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic

/-! Exact record and coverage semantics for the archived Class 65
middle-window certificate. Matrix and analytic checks attach separately
to the same records. -/

namespace PeriodicAcoustic.Class65

/-- The four integer fields in one archived line. The energy unit is
one hundredth of normalized physical energy. -/
structure MiddleWindowRow where
  lowerHundredths : ℕ
  upperHundredths : ℕ
  phaseCode : ℤ
  pad : ℕ
  deriving DecidableEq, Repr

namespace MiddleWindowRow

def isAnalytic (r : MiddleWindowRow) : Bool := decide (r.phaseCode < 0)

/-- Nonnegative codes split into the two transverse phase numerators,
each measured in eighths. -/
def phaseEighths (r : MiddleWindowRow) : ℕ × ℕ :=
  (r.phaseCode.toNat/8,r.phaseCode.toNat%8)

noncomputable def lowerEnergy (r : MiddleWindowRow) : ℝ := (r.lowerHundredths : ℝ)/100

noncomputable def upperEnergy (r : MiddleWindowRow) : ℝ := (r.upperHundredths : ℝ)/100

noncomputable def energies (r : MiddleWindowRow) : Set ℝ := Set.Icc r.lowerEnergy r.upperEnergy

def fieldsValid (r : MiddleWindowRow) : Bool :=
  if r.isAnalytic then
    decide (r.phaseCode = -1 ∧ r.pad = 0)
  else
    decide (0 ≤ r.phaseCode ∧ r.phaseCode < 64 ∧ 0 < r.pad ∧ r.pad ≤ 23)

end MiddleWindowRow

/-- The final endpoint of a strictly ordered, exactly contiguous list
of closed intervals. -/
def middleChainEnd : ℕ → List MiddleWindowRow → Option ℕ
  | start, [] => some start
  | start, r :: rows =>
    if r.lowerHundredths = start ∧ start < r.upperHundredths then
      middleChainEnd r.upperHundredths rows
    else none

theorem middleChainEnd_append (start : ℕ) (first second : List MiddleWindowRow) :
    middleChainEnd start (first ++ second) =
      (middleChainEnd start first).bind (fun next => middleChainEnd next second) := by
  induction first generalizing start with
  | nil => rfl
  | cons r rows ih =>
    simp only [List.cons_append,middleChainEnd]
    split <;> simp_all

/-- Every energy in the full closed range belongs to at least one
checked closed interval, including the final endpoint. -/
theorem exists_middleWindowRow_of_chainEnd (rows : List MiddleWindowRow) (hRows : rows ≠ [])
    (start last : ℕ) (hEnd : middleChainEnd start rows = some last)
    (e : ℝ) (he : e ∈ Set.Icc ((start : ℝ)/100) ((last : ℝ)/100)) :
    ∃ r ∈ rows, e ∈ r.energies := by
  induction rows generalizing start e with
  | nil => exact (hRows rfl).elim
  | cons r rows ih =>
    simp only [middleChainEnd] at hEnd
    split at hEnd
    · rename_i hRow
      by_cases hWithin : e ≤ r.upperEnergy
      · refine ⟨r, by simp, ?_, hWithin⟩
        simpa [MiddleWindowRow.lowerEnergy,hRow.1] using he.1
      · cases rows with
        | nil =>
          have hLast : r.upperHundredths = last := Option.some.inj hEnd
          exact (hWithin (by simpa [MiddleWindowRow.upperEnergy,hLast] using he.2)).elim
        | cons s rows =>
          obtain ⟨t,ht,hEnergy⟩ := ih (List.cons_ne_nil _ _) r.upperHundredths hEnd e
            ⟨(lt_of_not_ge hWithin).le,he.2⟩
          exact ⟨t,List.mem_cons_of_mem _ ht,hEnergy⟩
    · contradiction

end PeriodicAcoustic.Class65
