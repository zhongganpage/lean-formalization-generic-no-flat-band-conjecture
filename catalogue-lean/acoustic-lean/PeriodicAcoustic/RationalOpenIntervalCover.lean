import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! A finite cover by open intervals with rational endpoints can be checked
exactly on the left endpoint of the target and the right endpoints of the
covering intervals lying in the target. -/

open Set

namespace PeriodicAcoustic
namespace RationalOpenIntervalCover

/-- Check whether a rational point lies in an open member interval. -/
def pointCheck (intervals : List (ℚ × ℚ)) (x : ℚ) : Bool :=
  intervals.any fun p => decide (p.1 < x ∧ x < p.2)

theorem pointCheck_iff (intervals : List (ℚ × ℚ)) (x : ℚ) :
    pointCheck intervals x = true ↔ ∃ p ∈ intervals, p.1 < x ∧ x < p.2 := by
  simp [pointCheck, List.any_eq_true]

/-- Check open coverage of a nonempty closed rational target, viewed as a
real interval. Every interval may be entered in any order. -/
def check (intervals : List (ℚ × ℚ)) (lo hi : ℚ) : Bool :=
  decide (lo ≤ hi) && pointCheck intervals lo &&
    intervals.all fun p =>
      if lo ≤ p.2 ∧ p.2 ≤ hi then pointCheck intervals p.2 else true

theorem check_iff (intervals : List (ℚ × ℚ)) (lo hi : ℚ) :
    check intervals lo hi = true ↔ lo ≤ hi ∧
      ∀ x ∈ Icc (lo : ℝ) (hi : ℝ), ∃ p ∈ intervals, (p.1 : ℝ) < x ∧ x < (p.2 : ℝ) := by
  rw [check, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨horder,hstart⟩,hpoints⟩
    refine ⟨horder,fun x hx => ?_⟩
    classical
    by_contra hmiss
    obtain ⟨start,hstartMem,hstartL,hstartR⟩ := (pointCheck_iff _ _).mp hstart
    let candidates := intervals.toFinset.filter fun p => (p.1 : ℝ) < x
    let ends := candidates.image Prod.snd
    have hstartLeft : (start.1 : ℝ) < (lo : ℝ) := by exact_mod_cast hstartL
    have hstartEnd : start.2 ∈ ends :=
      Finset.mem_image.mpr ⟨start,Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr hstartMem,hstartLeft.trans_le hx.1⟩,rfl⟩
    have hnonempty : ends.Nonempty := ⟨_,hstartEnd⟩
    let y := ends.max' hnonempty
    have hy : y ∈ ends := Finset.max'_mem _ _
    obtain ⟨left,hleft,heq⟩ := Finset.mem_image.mp hy
    obtain ⟨hleftMem,hleftL⟩ := Finset.mem_filter.mp hleft
    have hyx : (y : ℝ) ≤ x := by
      by_contra hlt
      exact hmiss ⟨left,List.mem_toFinset.mp hleftMem,hleftL,by simpa [heq] using lt_of_not_ge hlt⟩
    have hyLo : lo ≤ y := hstartR.le.trans (Finset.le_max' _ _ hstartEnd)
    have hyHi : y ≤ hi := by exact_mod_cast hyx.trans hx.2
    have hyCheck := hpoints left (List.mem_toFinset.mp hleftMem)
    rw [heq] at hyCheck
    have hyPoint : pointCheck intervals y = true := by simpa [hyLo,hyHi] using hyCheck
    obtain ⟨p,hpmem,hpl,hpr⟩ := (pointCheck_iff _ _).mp hyPoint
    have hplR : (p.1 : ℝ) < (y : ℝ) := by exact_mod_cast hpl
    have hpRight : p.2 ∈ ends :=
      Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr hpmem,hplR.trans_le hyx⟩,rfl⟩
    exact (not_lt_of_ge (Finset.le_max' _ _ hpRight)) hpr
  · rintro ⟨horder,hcovers⟩
    have htest (x : ℚ) (hx : x ∈ Icc lo hi) : pointCheck intervals x = true := by
      obtain ⟨p,hp,hpl,hpr⟩ := hcovers (x : ℝ) ⟨by exact_mod_cast hx.1, by exact_mod_cast hx.2⟩
      exact (pointCheck_iff _ _).mpr ⟨p,hp,by exact_mod_cast hpl,by exact_mod_cast hpr⟩
    refine ⟨⟨horder,htest lo ⟨le_rfl,horder⟩⟩,fun p _ => ?_⟩
    split
    · exact htest p.2 ‹lo ≤ p.2 ∧ p.2 ≤ hi›
    · rfl

theorem overlap_example_passes : check [(-1,1),(0,2)] 0 1 = true := by decide

theorem touching_intervals_fail : check [(-1,1),(1,3)] 0 2 = false := by decide

end RationalOpenIntervalCover
end PeriodicAcoustic
